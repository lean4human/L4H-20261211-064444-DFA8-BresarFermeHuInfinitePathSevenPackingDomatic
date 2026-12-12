import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import PackingCertificate

namespace PackingSeven

def residue (x : ℤ) : Fin 14 :=
  ⟨(x % 14).toNat, by omega⟩

def radius : Fin 14 → ℕ :=
  ![4, 3, 5, 2, 6, 1, 4, 2, 3, 5, 2, 6, 1, 2]

def color : Fin 14 → Fin 7 :=
  ![0, 6, 4, 3, 1, 5, 2, 0, 6, 3, 4, 5, 1, 2]

def f (x : ℤ) : ℕ := radius (residue x)

def c (x : ℤ) : Fin 7 := color (residue x)

theorem residue_add (x d : ℤ) :
    residue (x + d) = residue ((residue x).val + d) := by
  apply Fin.ext
  simp only [residue]
  omega

theorem radius_bounds :
    ∀ i : Fin 14, 1 ≤ radius i ∧ radius i ≤ 6 := by decide

theorem separation_check :
    ∀ (i : Fin 14) (k : Fin 13), k.val ≠ 6 →
      radius i = radius (residue ((i.val : ℤ) + k.val - 6)) →
        (radius i : ℤ) < |(k.val : ℤ) - 6| := by decide

theorem domination_check :
    ∀ (i : Fin 14) (j : Fin 7), ∃ k : Fin 13,
      color (residue ((i.val : ℤ) + k.val - 6)) = j ∧
      |(k.val : ℤ) - 6| ≤ (radius (residue ((i.val : ℤ) + k.val - 6)) : ℤ) := by decide

theorem equality_separated (u v : ℤ) (hne : u ≠ v) (heq : f u = f v) :
    (f u : ℤ) < |u - v| := by
  by_cases hdist : |u - v| ≤ 6
  · have lo := (abs_le.mp hdist).1
    have hi := (abs_le.mp hdist).2
    let k : Fin 13 := ⟨(v - u + 6).toNat, by omega⟩
    have hk : (k.val : ℤ) - 6 = v - u := by dsimp [k]; omega
    have hk_ne : k.val ≠ 6 := by
      intro h
      rw [h] at hk
      omega
    have he : residue v = residue (((residue u).val : ℤ) + k.val - 6) := by
      have hv : v = u + ((k.val : ℤ) - 6) := by omega
      rw [hv, residue_add]
      congr 1
      ring
    have h := separation_check (residue u) k hk_ne (by
      rw [← he]
      exact heq)
    change (f u : ℤ) < |(k.val : ℤ) - 6| at h
    rw [hk, abs_sub_comm] at h
    exact h
  · have hu := (radius_bounds (residue u)).2
    change f u ≤ 6 at hu
    omega

theorem dominates (x : ℤ) (i : Fin 7) :
    ∃ a, c a = i ∧ |x - a| ≤ (f a : ℤ) := by
  obtain ⟨k, hcolor, hdist⟩ := domination_check (residue x) i
  let a : ℤ := x + ((k.val : ℤ) - 6)
  have hr : residue a = residue (((residue x).val : ℤ) + k.val - 6) := by
    dsimp [a]
    rw [residue_add]
    congr 1
    ring
  refine ⟨a, ?_, ?_⟩
  · simpa only [c, hr] using hcolor
  · rw [← hr] at hdist
    change |(k.val : ℤ) - 6| ≤ (f a : ℤ) at hdist
    rw [abs_sub_comm, show a - x = (k.val : ℤ) - 6 by dsimp [a]; ring]
    exact hdist

def coverage (word : List ℕ) : ℕ :=
  ((Finset.range 11).filter fun (i : ℕ) => (Int.natAbs ((i : ℤ) - 5)) ≤ word[i]?.getD 0).card

def window (g : ℤ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => g n :: window g n

@[simp] theorem window_length (g : ℤ → ℕ) (n : ℕ) :
    (window g n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [window, ih]

theorem get_window (g : ℤ → ℕ) (n i : ℕ) (hi : i < (window g n).length) :
    (window g n)[i] = g ((n : ℤ) - 1 - i) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    cases i with
    | zero =>
      change g (n : ℤ) = _
      congr 1
      omega
    | succ i =>
      have h' : i < (window g n).length := by simp at hi ⊢; omega
      change (window g n)[i] = _
      rw [ih i h']
      congr 1
      omega

theorem window_coverage (g : ℤ → ℕ) (part : ℤ → Fin 7)
    (bounds : ∀ x, 1 ≤ g x ∧ g x ≤ 5)
    (dom : ∀ x (i : Fin 7), ∃ a, part a = i ∧ |x - a| ≤ (g a : ℤ))
    (n : ℕ) (hn : 10 ≤ n) :
    7 ≤ coverage (window g (n + 1)) := by
  classical
  choose place hcolor hdist using dom ((n : ℤ) - 5)
  let offset (i : Fin 7) : ℕ := ((n : ℤ) - place i).toNat
  have hoff (i : Fin 7) : (offset i : ℤ) = (n : ℤ) - place i := by
    have h := (bounds (place i)).2
    have h' := (abs_le.mp (hdist i)).1
    dsimp [offset]
    omega
  have small (i : Fin 7) : offset i < 11 := by
    have h := (bounds (place i)).2
    have h' := (abs_le.mp (hdist i)).2
    have hh := hoff i
    omega
  have hcover : Set.MapsTo offset (Finset.univ : Finset (Fin 7))
      ((Finset.range 11).filter fun i : ℕ =>
        Int.natAbs ((i : ℤ) - 5) ≤ (window g (n + 1))[i]?.getD 0) := by
    intro i _
    change offset i ∈ ((Finset.range 11).filter fun k : ℕ =>
      Int.natAbs ((k : ℤ) - 5) ≤ (window g (n + 1))[k]?.getD 0)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (small i), ?_⟩
    have hb : offset i < (window g (n + 1)).length := by
      rw [window_length]
      have := small i
      omega
    rw [List.getElem?_eq_getElem hb, Option.getD_some, get_window]
    have hre : ((n + 1 : ℕ) : ℤ) - 1 - (offset i : ℤ) = place i := by
      have := hoff i
      omega
    rw [hre]
    have heq : (offset i : ℤ) - 5 = (n : ℤ) - 5 - place i := by
      have := hoff i
      omega
    rw [heq]
    exact_mod_cast (show (Int.natAbs ((n : ℤ) - 5 - place i) : ℤ) ≤ g (place i) by
      simpa only [Int.natCast_natAbs] using hdist i)
  have hinj : Set.InjOn offset (Finset.univ : Finset (Fin 7)) := by
    intro i _ j _ h
    have hplace : place i = place j := by
      have h1 := hoff i
      have h2 := hoff j
      omega
    rw [← hcolor i, ← hcolor j, hplace]
  have h := Finset.card_le_card_of_injOn offset hcover hinj
  simpa only [Finset.card_univ, Fintype.card_fin, coverage] using h

theorem index_distance (i : ℕ) :
    Int.natAbs ((i : ℤ) - 5) = max (i - 5) (5 - i) := by
  suffices h : ((Int.natAbs ((i : ℤ) - 5) : ℕ) : ℤ) =
      ((max (i - 5) (5 - i) : ℕ) : ℤ) by exact_mod_cast h
  rw [Int.natCast_natAbs]
  by_cases h : 5 ≤ i
  · rw [max_eq_left (by omega), abs_of_nonneg (by omega)]
    omega
  · rw [max_eq_right (by omega), abs_of_nonpos (by omega)]
    omega

theorem windowCapacity_eq (word : List ℕ) :
    windowCapacity word = coverage word := by
  simp [windowCapacity, coverage, index_distance, List.countP_eq_length_filter,
    Finset.card, Finset.filter_val, Finset.range_val, Multiset.range]

theorem next_allowed (g : ℤ → ℕ) (part : ℤ → Fin 7)
    (bounds : ∀ x, 1 ≤ g x ∧ g x ≤ 5)
    (sep : ∀ u v, u ≠ v → g u = g v → (g u : ℤ) < |u - v|)
    (dom : ∀ x (i : Fin 7), ∃ a, part a = i ∧ |x - a| ≤ (g a : ℤ))
    (n : ℕ) : canAppend (window g n) (g n) = true := by
  simp only [canAppend, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, decide_eq_true_eq, window_length]
  constructor
  · intro h
    obtain ⟨i, hi, hEq⟩ := List.mem_take_iff_getElem.mp h
    have hi' := (Nat.lt_min.mp hi).1
    rw [get_window] at hEq
    have hd := sep (n : ℤ) ((n : ℤ) - 1 - i) (by omega) hEq.symm
    have habs : |(n : ℤ) - ((n : ℤ) - 1 - i)| = (i : ℤ) + 1 := by
      rw [abs_of_nonneg (by omega)]
      omega
    rw [habs] at hd
    omega
  · by_cases hn : n < 10
    · exact Or.inl hn
    · exact Or.inr (by rw [windowCapacity_eq]; exact window_coverage g part bounds dom n (by omega))

theorem follows_window (g : ℤ → ℕ) (part : ℤ → Fin 7)
    (bounds : ∀ x, 1 ≤ g x ∧ g x ≤ 5)
    (sep : ∀ u v, u ≠ v → g u = g v → (g u : ℤ) < |u - v|)
    (dom : ∀ x (i : Fin 7), ∃ a, part a = i ∧ |x - a| ≤ (g a : ℤ))
    (k n : ℕ) : noContinuation k (window g n) = false := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    apply Bool.eq_false_of_not_eq_true
    intro h
    rw [noContinuation, List.all_eq_true] at h
    have hm : g n ∈ [1, 2, 3, 4, 5] := by
      have hb := bounds n
      simp
      omega
    have h' := h (g n) hm
    rw [next_allowed g part bounds sep dom] at h'
    simp only [Bool.not_true, Bool.false_or] at h'
    have h'' := ih (n + 1)
    rw [window] at h''
    simp [h''] at h'

theorem excludes_five (hno : noContinuation 23 [] = true)
    (g : ℤ → ℕ) (part : ℤ → Fin 7)
    (bounds : ∀ x, 1 ≤ g x ∧ g x ≤ 5)
    (sep : ∀ u v, u ≠ v → g u = g v → (g u : ℤ) < |u - v|)
    (dom : ∀ x (i : Fin 7), ∃ a, part a = i ∧ |x - a| ≤ (g a : ℤ)) : False := by
  have h := follows_window g part bounds sep dom 23 0
  rw [window, hno] at h
  exact Bool.noConfusion h

end PackingSeven
