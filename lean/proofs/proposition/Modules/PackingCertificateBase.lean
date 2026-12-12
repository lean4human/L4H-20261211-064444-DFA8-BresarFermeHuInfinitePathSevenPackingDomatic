import Mathlib.Data.List.Basic

namespace PackingSeven

def windowCapacity (word : List ℕ) : ℕ :=
  (List.range 11).countP (fun i => decide (max (i - 5) (5 - i) ≤ word[i]?.getD 0))

def canAppend (word : List ℕ) (r : ℕ) : Bool :=
  !(word.take r).contains r &&
    decide (word.length < 10 ∨ 7 ≤ windowCapacity (r :: word))

def noContinuation : ℕ → List ℕ → Bool
  | 0, _ => false
  | n + 1, word => [1, 2, 3, 4, 5].all (fun r =>
    !(canAppend word r) || noContinuation n (r :: word))

def packingStep (word : List ℕ) : List (List ℕ) :=
  ([1, 2, 3, 4, 5].filter (canAppend word)).map (· :: word)

def frontier : ℕ → List ℕ → List (List ℕ)
  | 0, word => [word]
  | k + 1, word => (packingStep word).flatMap (frontier k)

theorem from_frontier {n : ℕ} (k : ℕ) (word : List ℕ)
    (h : ∀ q ∈ frontier k word, noContinuation n q = true) :
    noContinuation (k + n) word = true := by
  induction k generalizing word with
  | zero =>
    have h' := h word
    simpa [frontier] using h'
  | succ k ih =>
    rw [Nat.succ_add, noContinuation, List.all_eq_true]
    intro r hr
    by_cases ha : canAppend word r = true
    · simp only [ha, Bool.not_true, Bool.false_or]
      apply ih
      intro q hq
      exact h q (List.mem_flatMap.mpr ⟨r :: word,
        List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ha⟩, rfl⟩, hq⟩)
    · cases hv : canAppend word r <;> simp_all

end PackingSeven
