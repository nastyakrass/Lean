import Mathlib
import Aesop
import Mathlib.Tactic

namespace ReDoS

/-- Синтаксис регулярных выражений. -/
inductive Regex where
  | empty : Regex
  | eps   : Regex
  | char  : Char → Regex
  | alt   : Regex → Regex → Regex
  | seq   : Regex → Regex → Regex
  | star  : Regex → Regex
  deriving Repr, DecidableEq

/-- Запуск продолжения `k` на оставшейся строке `s`. -/
def runCont (fuel : Nat) (runFn : Nat → Regex → List Char → List Regex → Bool × Nat)
    (s : List Char) (k : List Regex) : Bool × Nat :=
  match k with
  | []      => (s.isEmpty, 1)
  | r' :: k' =>
    let res := runFn fuel r' s k'
    (res.1, 1 + res.2)

/-- Наивный CPS-матчер с бэктрекингом и ранним выходом при совпадении.
    Возвращает `(совпало_ли, число_шагов)`. -/
def run : Nat → Regex → List Char → List Regex → Bool × Nat
  | 0, _, _, _ => (false, 0)
  | fuel + 1, r, s, k =>
    let runCont (s' : List Char) (k' : List Regex) : Bool × Nat :=
      match k' with
      | []       => (s'.isEmpty, 1)
      | r' :: kr =>
        let res := run fuel r' s' kr
        (res.1, 1 + res.2)
    match r with
    | .empty => (false, 1)
    | .eps   => runCont s k
    | .char c =>
      match s with
      | x :: xs =>
        if x == c then
          runCont xs k
        else
          (false, 1)
      | [] => (false, 1)
    | .alt r1 r2 =>
      let res1 := run fuel r1 s k
      if res1.1 then
        (true, 1 + res1.2)
      else
        let res2 := run fuel r2 s k
        (res2.1, 1 + res1.2 + res2.2)
    | .seq r1 r2 =>
      let res := run fuel r1 s (r2 :: k)
      (res.1, 1 + res.2)
    | .star r1 =>
      let tryMore := run fuel r1 s (.star r1 :: k)
      if tryMore.1 then
        (true, 1 + tryMore.2)
      else
        let tryStop := runCont s k
        (tryStop.1, 1 + tryMore.2 + tryStop.2)

/-- Последовательное сопоставление фиксированного списка символов. -/
def seqOfList : List Char → Regex
  | []      => .eps
  | c :: cs => .seq (.char c) (seqOfList cs)

/-- Повторение блока `u` ровно `m` раз. -/
def repeatBlock : Nat → List Char → List Char
  | 0,     _ => []
  | m + 1, u => u ++ repeatBlock m u

/-- Класс регулярок `(u | u ++ u)* ++ suffix` с непустым блоком `u`. -/
structure AmbiguousStar where
  u         : List Char
  hNonEmpty : u ≠ []
  suffix    : Regex

def AmbiguousStar.body (a : AmbiguousStar) : Regex :=
  .alt (seqOfList a.u) (seqOfList (a.u ++ a.u))

def AmbiguousStar.toRegex (a : AmbiguousStar) : Regex :=
  .seq (.star a.body) a.suffix

theorem run_seqOfList (p rest : List Char) (k : List Regex) (fuel : Nat) :
    let res := run (fuel + 2 * p.length + 1) (seqOfList p) (p ++ rest) k
    let cont := runCont fuel run rest k
    res.1 = cont.1 ∧ cont.2 ≤ res.2 := by
  induction p generalizing fuel with
  | nil =>
    simp [seqOfList, run]
    aesop
  | cons c cs ih =>
    dsimp only
    have hfuel :
        fuel + 2 * (c :: cs).length + 1 =
          (fuel + 2 * cs.length + 1) + 1 + 1 := by
      simp [List.length_cons]
      omega
    rw [hfuel]
    simp only [seqOfList, List.cons_append]
    rw [run]
    dsimp only
    rw [run]
    simp only [beq_self_eq_true, ↓reduceIte, runCont]
    have hstep := ih fuel
    dsimp only [runCont] at hstep ⊢
    exact ⟨hstep.1, by omega⟩



/-- Запас `fuel` на один шаг раскрытия `.star a.body` с веткой `u ++ u`. -/
def stepCost (a : AmbiguousStar) : Nat :=
  4 * a.u.length + 4

/-- Пункт 1: ни один хвост `repeatBlock j a.u` при `j ≤ m`
    не матчится с `a.suffix` (при любом бюджете `fuel`). -/
def NoSuffixMatch (a : AmbiguousStar) (m : Nat) : Prop :=
  ∀ (j fuel : Nat), j ≤ m →
    (run fuel a.suffix (repeatBlock j a.u) List.nil).1 = false

/-- Вспомогательная монотонность `run_seqOfList` для произвольного `fuel ≥ 2 * p.length + 1`. -/
theorem run_seqOfList_ge (p rest : List Char) (k : List Regex) (fuel : Nat)
    (hf : 2 * p.length + 1 ≤ fuel) :
    let rem := fuel - (2 * p.length + 1)
    let res := run fuel (seqOfList p) (p ++ rest) k
    let cont := runCont rem run rest k
    res.1 = cont.1 ∧ cont.2 ≤ res.2 := by
  have heq : fuel = (fuel - (2 * p.length + 1)) + 2 * p.length + 1 := by omega
  simpa [← heq] using run_seqOfList p rest k (fuel - (2 * p.length + 1))

theorem star_unfold_step (a : AmbiguousStar) (n fuel : Nat)
    (hno : NoSuffixMatch a (n + 2))
    (hf : (n + 3) * stepCost a ≤ fuel) :
    let st := Regex.star a.body
    let r2 := run fuel st (repeatBlock (n + 2) a.u) (a.suffix :: List.nil)
    let r1 := run (fuel - (2 * a.u.length + 3)) st (repeatBlock (n + 1) a.u) (a.suffix :: List.nil)
    let r0 := run (fuel - (4 * a.u.length + 3)) st (repeatBlock n a.u) (a.suffix :: List.nil)
    (r1.1 = false → r0.1 = false →
      r2.1 = false ∧ 1 + r1.2 + r0.2 ≤ r2.2) := by
  intro st r2 r1 r0 h1 h0
  have hsc : stepCost a = 4 * a.u.length + 4 := rfl
  have hf_ge : 4 * a.u.length + 4 ≤ fuel := by
    have : 1 * stepCost a ≤ (n + 3) * stepCost a :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hrep2 : repeatBlock (n + 2) a.u = a.u ++ repeatBlock (n + 1) a.u := rfl
  have hrep2' : repeatBlock (n + 2) a.u = (a.u ++ a.u) ++ repeatBlock n a.u := by
    simp only [repeatBlock, List.append_assoc]
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 =>
      have hb1 := run_seqOfList_ge a.u (repeatBlock (n + 1) a.u) (st :: a.suffix :: List.nil) f2 (by omega)
      have hb2 := run_seqOfList_ge (a.u ++ a.u) (repeatBlock n a.u) (st :: a.suffix :: List.nil) f2
        (by simp only [List.length_append]; omega)
      have hrem1 : f2 - (2 * a.u.length + 1) = Nat.succ (Nat.succ f2) - (2 * a.u.length + 3) := by
        omega
      have hrem2 : f2 - (2 * (a.u ++ a.u).length + 1) =
          Nat.succ (Nat.succ f2) - (4 * a.u.length + 3) := by
        simp only [List.length_append]
        omega
      have hsuf : (run (f2 + 1) a.suffix (a.u ++ repeatBlock (n + 1) a.u) List.nil).1 = false := by
        rw [← hrep2]
        exact hno (n + 2) (f2 + 1) (Nat.le_refl _)
      dsimp only [r2, st, AmbiguousStar.body]
      rw [run]
      dsimp only
      rw [run]
      dsimp only
      rw [hrep2]
      have hres1_false :
          (run f2 (seqOfList a.u) (a.u ++ repeatBlock (n + 1) a.u)
            (Regex.star a.body :: a.suffix :: List.nil)).1 = false := by
        rw [hb1.1]
        simpa only [runCont, hrem1, st] using h1
      have hres2_false :
          (run f2 (seqOfList (a.u ++ a.u)) (a.u ++ repeatBlock (n + 1) a.u)
            (Regex.star a.body :: a.suffix :: List.nil)).1 = false := by
        rw [← hrep2, hrep2', hb2.1]
        simpa only [runCont, hrem2, st] using h0
      dsimp only [AmbiguousStar.body] at hres1_false hres2_false
      simp only [hres1_false, hres2_false, Bool.false_eq_true, ↓reduceIte, hsuf]
      constructor
      · trivial
      · have hc1 :
            1 + r1.2 ≤
              (run f2 (seqOfList a.u) (a.u ++ repeatBlock (n + 1) a.u)
                (Regex.star ((seqOfList a.u).alt (seqOfList (a.u ++ a.u))) :: a.suffix :: List.nil)).2 := by
          simpa only [runCont, hrem1, st, AmbiguousStar.body] using hb1.2
        have hc2 :
            1 + r0.2 ≤
              (run f2 (seqOfList (a.u ++ a.u)) (a.u ++ repeatBlock (n + 1) a.u)
                (Regex.star ((seqOfList a.u).alt (seqOfList (a.u ++ a.u))) :: a.suffix :: List.nil)).2 := by
          rw [← hrep2, hrep2']
          simpa only [runCont, hrem2, st, AmbiguousStar.body] using hb2.2
        omega

/-- Рекуррентное дерево вызовов Фибоначчи. -/
def treeCalls : Nat → Nat
  | 0     => 1
  | 1     => 2
  | n + 2 => 1 + treeCalls (n + 1) + treeCalls n

theorem treeCalls_mono : ∀ {m n : Nat}, m ≤ n → treeCalls m ≤ treeCalls n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    cases k with
    | zero => simp_all[treeCalls]
    | succ j =>
      simp only [treeCalls]
      omega

theorem treeCalls_exp (k : Nat) : 2 ^ k ≤ treeCalls (2 * k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hmul, treeCalls, Nat.pow_succ]
    have hmono : treeCalls (2 * k) ≤ treeCalls (2 * k + 1) :=
      treeCalls_mono (by omega)
    omega

private theorem run_seqOfList_cons_nil (f : Nat) (c : Char) (cs : List Char) (k : List Regex) :
    run (f + 1 + 1) (seqOfList (c :: cs)) List.nil k = (false, 2) := by
  simp only [seqOfList]
  rw [run]
  simp
  rw [run]
  aesop

private theorem run_seqOfList_too_long :
    ∀ (p s : List Char) (fuel : Nat) (k : List Regex),
      s.length < p.length →
      (run fuel (seqOfList p) s k).1 = false
  | [], _, _, _, h => by simp at h
  | c :: cs, s, fuel, k, h => by
    cases fuel with
    | zero => rfl
    | succ f1 =>
      rw [seqOfList, run]
      dsimp only
      cases f1 with
      | zero => rfl
      | succ f2 =>
        simp [run]

        cases s with
        | nil => rfl
        | cons x xs =>
          by_cases hxc : x = c
          · simp only [hxc, beq_self_eq_true, ↓reduceIte, runCont]
            exact run_seqOfList_too_long cs xs f2 k (by simp [List.length_cons] at h; omega)
          · simp only [beq_iff_eq, hxc, ↓reduceIte]



/-- Сильная индукция по числу блоков `m`: цикл проваливается и делает
    не меньше `treeCalls m` шагов. -/
theorem star_lower_bound (a : AmbiguousStar) :
    ∀ (m fuel : Nat),
      NoSuffixMatch a m →
      (m + 1) * stepCost a ≤ fuel →
      let res := run fuel (.star a.body) (repeatBlock m a.u) (a.suffix :: List.nil)
      res.1 = false ∧ treeCalls m ≤ res.2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro fuel hno hf
    have hsc : stepCost a = 4 * a.u.length + 4 := rfl
    have hno_sub : ∀ {j : Nat}, j ≤ m → NoSuffixMatch a j := by
      intro j hj i f hi
      exact hno i f (Nat.le_trans hi hj)
    match m with
     | 0 =>
      cases fuel with
      | zero =>
        have : 0 < stepCost a := by simp only [stepCost]; omega
        omega
      | succ f1 =>
        cases f1 with
        | zero =>
          have : 1 < stepCost a := by simp only [stepCost]; omega
          omega
        | succ f2 =>
          cases f2 with
          | zero =>
            have : 2 < stepCost a := by simp only [stepCost]; omega
            omega
          | succ f3 =>
            cases f3 with
            | zero =>
              have : 3 < stepCost a := by simp only [stepCost]; omega
              omega
            | succ f4 =>
              rcases List.exists_cons_of_ne_nil a.hNonEmpty with ⟨c, cs, hu⟩
              have hbody :
                  run (f4 + 3) a.body List.nil (Regex.star a.body :: a.suffix :: List.nil) =
                    (false, 5) := by
                simp only [AmbiguousStar.body, hu, List.cons_append]
                rw [show f4 + 3 = (f4 + 1 + 1) + 1 by omega, run]
                dsimp only
                rw [run_seqOfList_cons_nil, run_seqOfList_cons_nil]
                rfl
              have hsuf : (run (f4 + 3) a.suffix List.nil List.nil).1 = false := by
                simpa only [repeatBlock] using hno 0 (f4 + 3) (Nat.le_refl 0)
              dsimp only
              rw [run]
              dsimp only
              rw [show repeatBlock 0 a.u = List.nil from rfl, hbody]
              simp only [Bool.false_eq_true, ↓reduceIte, hsuf, treeCalls]
              exact ⟨trivial, by omega⟩
     | 1 =>
      cases fuel with
      | zero =>
        have : 0 < 2 * stepCost a := by simp only [stepCost]; omega
        omega
      | succ f1 =>
        cases f1 with
        | zero =>
          have : 1 < 2 * stepCost a := by simp only [stepCost]; omega
          omega
        | succ f2 =>
          have hb1 := run_seqOfList_ge a.u List.nil (Regex.star a.body :: a.suffix :: List.nil) f2
            (by simp only [stepCost] at hf; omega)
          have h0 := ih 0 (by omega) (f2 - (2 * a.u.length + 1)) (hno_sub (by omega))
            (by simp only [stepCost] at hf ⊢; omega)
          have hrep1 : repeatBlock 1 a.u = a.u ++ List.nil := by simp only [repeatBlock]
          have hbranch1 :
              (run f2 (seqOfList a.u) (a.u ++ List.nil)
                (Regex.star a.body :: a.suffix :: List.nil)).1 = false ∧
              1 + (run (f2 - (2 * a.u.length + 1)) (.star a.body) List.nil
                (a.suffix :: List.nil)).2 ≤
                (run f2 (seqOfList a.u) (a.u ++ List.nil)
                  (Regex.star a.body :: a.suffix :: List.nil)).2 := by
            refine ⟨?_, ?_⟩
            · rw [hb1.1]
              simpa only [runCont, repeatBlock] using h0.1
            · simpa only [runCont, repeatBlock] using hb1.2
          have hbranch2 :
              (run f2 (seqOfList (a.u ++ a.u)) (a.u ++ List.nil)
                (Regex.star a.body :: a.suffix :: List.nil)).1 = false := by
            apply run_seqOfList_too_long
            have hpos : 0 < a.u.length := List.length_pos_of_ne_nil a.hNonEmpty
            simp only [List.length_append, List.length_nil]
            omega
          have hbody :
              (run (f2 + 1) a.body (a.u ++ List.nil)
                (Regex.star a.body :: a.suffix :: List.nil)).1 = false ∧
              1 + (run f2 (seqOfList a.u) (a.u ++ List.nil)
                (Regex.star a.body :: a.suffix :: List.nil)).2 ≤
                (run (f2 + 1) a.body (a.u ++ List.nil)
                  (Regex.star a.body :: a.suffix :: List.nil)).2 := by
            rw [AmbiguousStar.body, run]
            dsimp only
            dsimp only [AmbiguousStar.body] at hbranch1 hbranch2
            simp only [hbranch1.1, hbranch2, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, by omega⟩
          have hsuf : (run (f2 + 1) a.suffix (a.u ++ List.nil) List.nil).1 = false := by
            rw [← hrep1]
            exact hno 1 (f2 + 1) (Nat.le_refl 1)
          dsimp only
          rw [run]
          dsimp only
          rw [hrep1]
          dsimp only [AmbiguousStar.body] at hbody hbranch1 h0 ⊢
          simp only [hbody.1, Bool.false_eq_true, ↓reduceIte, hsuf, treeCalls]
          have h0c : 1 ≤ (run (f2 - (2 * a.u.length + 1))
              (Regex.star ((seqOfList a.u).alt (seqOfList (a.u ++ a.u)))) List.nil
              (a.suffix :: List.nil)).2 := by
            simpa only [repeatBlock, treeCalls] using h0.2
          exact ⟨trivial, by omega⟩
     | n + 2 =>
      have h1 := ih (n + 1) (by omega) (fuel - (2 * a.u.length + 3))
        (hno_sub (by omega)) (by
          have hadd1 : (n + 2 + 1) * stepCost a = (n + 1 + 1) * stepCost a + stepCost a :=
            Nat.succ_mul (n + 1 + 1) (stepCost a)
          omega)
      have h0 := ih n (by omega) (fuel - (4 * a.u.length + 3))
        (hno_sub (by omega)) (by
          have hmul : (n + 1 + 1) * stepCost a ≤ (n + 2 + 1) * stepCost a :=
            Nat.mul_le_mul_right (stepCost a) (by omega)
          have hadd0 : (n + 1 + 1) * stepCost a = (n + 1) * stepCost a + stepCost a :=
            Nat.succ_mul (n + 1) (stepCost a)
          omega)
      have hstep := star_unfold_step a n fuel hno hf h1.1 h0.1
      refine ⟨hstep.1, ?_⟩
      dsimp only at h1 h0 hstep ⊢
      simp only [treeCalls]
      omega

theorem ambiguousStar_exp_lower_bound (a : AmbiguousStar) (k fuel : Nat)
    (hno : NoSuffixMatch a (2 * k))
    (hf : (2 * k + 1) * stepCost a + 1 ≤ fuel) :
    2 ^ k ≤ (run fuel a.toRegex (repeatBlock (2 * k) a.u) List.nil).2 := by
  cases fuel with
  | zero => omega
  | succ f =>
    have hstar := star_lower_bound a (2 * k) f hno (by omega)
    have hexp := treeCalls_exp k
    dsimp only [AmbiguousStar.toRegex]
    rw [run]
    dsimp only
    omega

/-- Конкретная регулярка `(a | aa)* b`. -/
def classicReDoS : AmbiguousStar where
  u         := 'a' :: List.nil
  hNonEmpty := by simp only [ne_eq, reduceCtorEq, not_false_eq_true]
  suffix    := .char 'b'

/-- В повторении блока `['a']` нет символа `'b'`, поэтому `.char 'b'`
    проваливается на любом хвосте и при любом бюджете `fuel`. -/
theorem classicReDoS_noSuffixMatch (m : Nat) : NoSuffixMatch classicReDoS m := by
  intro j fuel _
  cases fuel with
  | zero => rfl
  | succ f =>
    cases j with
    | zero => rfl
    | succ j' =>
      dsimp only [classicReDoS, repeatBlock, List.cons_append, List.nil_append]
      rw [run]
      simp only [show ('a' == 'b') = false from rfl, Bool.false_eq_true, ↓reduceIte]

/-- Специализация общей теоремы для `(a | aa)* b` на входе из `2 * k` букв `'a'`. -/
theorem classicReDoS_exp (k : Nat) :
    2 ^ k ≤
      (run ((2 * k + 1) * stepCost classicReDoS + 1)
        classicReDoS.toRegex
        (repeatBlock (2 * k) classicReDoS.u)
        List.nil).2 :=
  ambiguousStar_exp_lower_bound classicReDoS k
    ((2 * k + 1) * stepCost classicReDoS + 1)
    (classicReDoS_noSuffixMatch (2 * k))
    (Nat.le_refl _)

/-- Замер `(совпало_ли, число_шагов)` на строке длины `2 * k` из букв `'a'`. -/
def measureClassic (k : Nat) : Nat × Bool × Nat :=
  let fuel := (2 * k + 1) * stepCost classicReDoS + 1
  let res := run fuel classicReDoS.toRegex (repeatBlock (2 * k) classicReDoS.u) List.nil
  (2 * k, res.1, res.2)

#eval measureClassic 0
#eval measureClassic 1
#eval measureClassic 2
#eval measureClassic 3
#eval measureClassic 4
#eval measureClassic 5
#eval measureClassic 6
#eval measureClassic 7


end ReDoS


