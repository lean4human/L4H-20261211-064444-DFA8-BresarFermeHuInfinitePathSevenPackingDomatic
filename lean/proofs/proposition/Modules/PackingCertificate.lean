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

private theorem frontier_four : frontier 4 [] = [
  [3, 1, 2, 1], [4, 1, 2, 1], [5, 1, 2, 1], [1, 3, 2, 1], [4, 3, 2, 1],
  [5, 3, 2, 1], [1, 4, 2, 1], [3, 4, 2, 1], [5, 4, 2, 1], [1, 5, 2, 1],
  [3, 5, 2, 1], [4, 5, 2, 1], [2, 1, 3, 1], [4, 1, 3, 1], [5, 1, 3, 1],
  [1, 2, 3, 1], [4, 2, 3, 1], [5, 2, 3, 1], [1, 4, 3, 1], [2, 4, 3, 1],
  [5, 4, 3, 1], [1, 5, 3, 1], [2, 5, 3, 1], [4, 5, 3, 1], [2, 1, 4, 1],
  [3, 1, 4, 1], [5, 1, 4, 1], [1, 2, 4, 1], [3, 2, 4, 1], [5, 2, 4, 1],
  [1, 3, 4, 1], [2, 3, 4, 1], [5, 3, 4, 1], [1, 5, 4, 1], [2, 5, 4, 1],
  [3, 5, 4, 1], [2, 1, 5, 1], [3, 1, 5, 1], [4, 1, 5, 1], [1, 2, 5, 1],
  [3, 2, 5, 1], [4, 2, 5, 1], [1, 3, 5, 1], [2, 3, 5, 1], [4, 3, 5, 1],
  [1, 4, 5, 1], [2, 4, 5, 1], [3, 4, 5, 1], [1, 3, 1, 2], [2, 3, 1, 2],
  [4, 3, 1, 2], [5, 3, 1, 2], [1, 4, 1, 2], [2, 4, 1, 2], [3, 4, 1, 2],
  [5, 4, 1, 2], [1, 5, 1, 2], [2, 5, 1, 2], [3, 5, 1, 2], [4, 5, 1, 2],
  [2, 1, 3, 2], [4, 1, 3, 2], [5, 1, 3, 2], [1, 4, 3, 2], [2, 4, 3, 2],
  [5, 4, 3, 2], [1, 5, 3, 2], [2, 5, 3, 2], [4, 5, 3, 2], [2, 1, 4, 2],
  [3, 1, 4, 2], [5, 1, 4, 2], [1, 3, 4, 2], [2, 3, 4, 2], [5, 3, 4, 2],
  [1, 5, 4, 2], [2, 5, 4, 2], [3, 5, 4, 2], [2, 1, 5, 2], [3, 1, 5, 2],
  [4, 1, 5, 2], [1, 3, 5, 2], [2, 3, 5, 2], [4, 3, 5, 2], [1, 4, 5, 2],
  [2, 4, 5, 2], [3, 4, 5, 2], [1, 2, 1, 3], [4, 2, 1, 3], [5, 2, 1, 3],
  [1, 4, 1, 3], [2, 4, 1, 3], [5, 4, 1, 3], [1, 5, 1, 3], [2, 5, 1, 3],
  [4, 5, 1, 3], [4, 1, 2, 3], [5, 1, 2, 3], [1, 4, 2, 3], [5, 4, 2, 3],
  [1, 5, 2, 3], [4, 5, 2, 3], [2, 1, 4, 3], [5, 1, 4, 3], [1, 2, 4, 3],
  [5, 2, 4, 3], [1, 5, 4, 3], [2, 5, 4, 3], [2, 1, 5, 3], [4, 1, 5, 3],
  [1, 2, 5, 3], [4, 2, 5, 3], [1, 4, 5, 3], [2, 4, 5, 3], [1, 2, 1, 4],
  [3, 2, 1, 4], [5, 2, 1, 4], [1, 3, 1, 4], [2, 3, 1, 4], [5, 3, 1, 4],
  [1, 5, 1, 4], [2, 5, 1, 4], [3, 5, 1, 4], [3, 1, 2, 4], [5, 1, 2, 4],
  [1, 3, 2, 4], [5, 3, 2, 4], [1, 5, 2, 4], [3, 5, 2, 4], [2, 1, 3, 4],
  [5, 1, 3, 4], [1, 2, 3, 4], [5, 2, 3, 4], [1, 5, 3, 4], [2, 5, 3, 4],
  [2, 1, 5, 4], [3, 1, 5, 4], [1, 2, 5, 4], [3, 2, 5, 4], [1, 3, 5, 4],
  [2, 3, 5, 4], [1, 2, 1, 5], [3, 2, 1, 5], [4, 2, 1, 5], [1, 3, 1, 5],
  [2, 3, 1, 5], [4, 3, 1, 5], [1, 4, 1, 5], [2, 4, 1, 5], [3, 4, 1, 5],
  [3, 1, 2, 5], [4, 1, 2, 5], [1, 3, 2, 5], [4, 3, 2, 5], [1, 4, 2, 5],
  [3, 4, 2, 5], [2, 1, 3, 5], [4, 1, 3, 5], [1, 2, 3, 5], [4, 2, 3, 5],
  [1, 4, 3, 5], [2, 4, 3, 5], [2, 1, 4, 5], [3, 1, 4, 5], [1, 2, 4, 5],
  [3, 2, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5]
] := by decide

private theorem after_3121 : noContinuation 19 [3, 1, 2, 1] = true := by
  decide +kernel

private theorem after_4121 : noContinuation 19 [4, 1, 2, 1] = true := by
  decide +kernel

private theorem after_5121 : noContinuation 19 [5, 1, 2, 1] = true := by
  decide +kernel

private theorem after_1321 : noContinuation 19 [1, 3, 2, 1] = true := by
  decide +kernel

private theorem after_4321 : noContinuation 19 [4, 3, 2, 1] = true := by
  decide +kernel

private theorem after_5321 : noContinuation 19 [5, 3, 2, 1] = true := by
  decide +kernel

private theorem after_1421 : noContinuation 19 [1, 4, 2, 1] = true := by
  decide +kernel

private theorem after_3421 : noContinuation 19 [3, 4, 2, 1] = true := by
  decide +kernel

private theorem after_5421 : noContinuation 19 [5, 4, 2, 1] = true := by
  decide +kernel

private theorem after_1521 : noContinuation 19 [1, 5, 2, 1] = true := by
  decide +kernel

private theorem after_3521 : noContinuation 19 [3, 5, 2, 1] = true := by
  decide +kernel

private theorem after_4521 : noContinuation 19 [4, 5, 2, 1] = true := by
  decide +kernel

private theorem after_2131 : noContinuation 19 [2, 1, 3, 1] = true := by
  decide +kernel

private theorem after_4131 : noContinuation 19 [4, 1, 3, 1] = true := by
  decide +kernel

private theorem after_5131 : noContinuation 19 [5, 1, 3, 1] = true := by
  decide +kernel

private theorem after_1231 : noContinuation 19 [1, 2, 3, 1] = true := by
  decide +kernel

private theorem after_4231 : noContinuation 19 [4, 2, 3, 1] = true := by
  decide +kernel

private theorem after_5231 : noContinuation 19 [5, 2, 3, 1] = true := by
  decide +kernel

private theorem after_1431 : noContinuation 19 [1, 4, 3, 1] = true := by
  decide +kernel

private theorem after_2431 : noContinuation 19 [2, 4, 3, 1] = true := by
  decide +kernel

private theorem after_5431 : noContinuation 19 [5, 4, 3, 1] = true := by
  decide +kernel

private theorem after_1531 : noContinuation 19 [1, 5, 3, 1] = true := by
  decide +kernel

private theorem after_2531 : noContinuation 19 [2, 5, 3, 1] = true := by
  decide +kernel

private theorem after_4531 : noContinuation 19 [4, 5, 3, 1] = true := by
  decide +kernel

private theorem after_2141 : noContinuation 19 [2, 1, 4, 1] = true := by
  decide +kernel

private theorem after_3141 : noContinuation 19 [3, 1, 4, 1] = true := by
  decide +kernel

private theorem after_5141 : noContinuation 19 [5, 1, 4, 1] = true := by
  decide +kernel

private theorem after_1241 : noContinuation 19 [1, 2, 4, 1] = true := by
  decide +kernel

private theorem after_3241 : noContinuation 19 [3, 2, 4, 1] = true := by
  decide +kernel

private theorem after_5241 : noContinuation 19 [5, 2, 4, 1] = true := by
  decide +kernel

private theorem after_1341 : noContinuation 19 [1, 3, 4, 1] = true := by
  decide +kernel

private theorem after_2341 : noContinuation 19 [2, 3, 4, 1] = true := by
  decide +kernel

private theorem after_5341 : noContinuation 19 [5, 3, 4, 1] = true := by
  decide +kernel

private theorem after_1541 : noContinuation 19 [1, 5, 4, 1] = true := by
  decide +kernel

private theorem after_2541 : noContinuation 19 [2, 5, 4, 1] = true := by
  decide +kernel

private theorem after_3541 : noContinuation 19 [3, 5, 4, 1] = true := by
  decide +kernel

private theorem after_2151 : noContinuation 19 [2, 1, 5, 1] = true := by
  decide +kernel

private theorem after_3151 : noContinuation 19 [3, 1, 5, 1] = true := by
  decide +kernel

private theorem after_4151 : noContinuation 19 [4, 1, 5, 1] = true := by
  decide +kernel

private theorem after_1251 : noContinuation 19 [1, 2, 5, 1] = true := by
  decide +kernel

private theorem after_3251 : noContinuation 19 [3, 2, 5, 1] = true := by
  decide +kernel

private theorem after_4251 : noContinuation 19 [4, 2, 5, 1] = true := by
  decide +kernel

private theorem after_1351 : noContinuation 19 [1, 3, 5, 1] = true := by
  decide +kernel

private theorem after_2351 : noContinuation 19 [2, 3, 5, 1] = true := by
  decide +kernel

private theorem after_4351 : noContinuation 19 [4, 3, 5, 1] = true := by
  decide +kernel

private theorem after_1451 : noContinuation 19 [1, 4, 5, 1] = true := by
  decide +kernel

private theorem after_2451 : noContinuation 19 [2, 4, 5, 1] = true := by
  decide +kernel

private theorem after_3451 : noContinuation 19 [3, 4, 5, 1] = true := by
  decide +kernel

private theorem after_1312 : noContinuation 19 [1, 3, 1, 2] = true := by
  decide +kernel

private theorem after_2312 : noContinuation 19 [2, 3, 1, 2] = true := by
  decide +kernel

private theorem after_4312 : noContinuation 19 [4, 3, 1, 2] = true := by
  decide +kernel

private theorem after_5312 : noContinuation 19 [5, 3, 1, 2] = true := by
  decide +kernel

private theorem after_1412 : noContinuation 19 [1, 4, 1, 2] = true := by
  decide +kernel

private theorem after_2412 : noContinuation 19 [2, 4, 1, 2] = true := by
  decide +kernel

private theorem after_3412 : noContinuation 19 [3, 4, 1, 2] = true := by
  decide +kernel

private theorem after_5412 : noContinuation 19 [5, 4, 1, 2] = true := by
  decide +kernel

private theorem after_1512 : noContinuation 19 [1, 5, 1, 2] = true := by
  decide +kernel

private theorem after_2512 : noContinuation 19 [2, 5, 1, 2] = true := by
  decide +kernel

private theorem after_3512 : noContinuation 19 [3, 5, 1, 2] = true := by
  decide +kernel

private theorem after_4512 : noContinuation 19 [4, 5, 1, 2] = true := by
  decide +kernel

private theorem after_2132 : noContinuation 19 [2, 1, 3, 2] = true := by
  decide +kernel

private theorem after_4132 : noContinuation 19 [4, 1, 3, 2] = true := by
  decide +kernel

private theorem after_5132 : noContinuation 19 [5, 1, 3, 2] = true := by
  decide +kernel

private theorem after_1432 : noContinuation 19 [1, 4, 3, 2] = true := by
  decide +kernel

private theorem after_2432 : noContinuation 19 [2, 4, 3, 2] = true := by
  decide +kernel

private theorem after_5432 : noContinuation 19 [5, 4, 3, 2] = true := by
  decide +kernel

private theorem after_1532 : noContinuation 19 [1, 5, 3, 2] = true := by
  decide +kernel

private theorem after_2532 : noContinuation 19 [2, 5, 3, 2] = true := by
  decide +kernel

private theorem after_4532 : noContinuation 19 [4, 5, 3, 2] = true := by
  decide +kernel

private theorem after_2142 : noContinuation 19 [2, 1, 4, 2] = true := by
  decide +kernel

private theorem after_3142 : noContinuation 19 [3, 1, 4, 2] = true := by
  decide +kernel

private theorem after_5142 : noContinuation 19 [5, 1, 4, 2] = true := by
  decide +kernel

private theorem after_1342 : noContinuation 19 [1, 3, 4, 2] = true := by
  decide +kernel

private theorem after_2342 : noContinuation 19 [2, 3, 4, 2] = true := by
  decide +kernel

private theorem after_5342 : noContinuation 19 [5, 3, 4, 2] = true := by
  decide +kernel

private theorem after_1542 : noContinuation 19 [1, 5, 4, 2] = true := by
  decide +kernel

private theorem after_2542 : noContinuation 19 [2, 5, 4, 2] = true := by
  decide +kernel

private theorem after_3542 : noContinuation 19 [3, 5, 4, 2] = true := by
  decide +kernel

private theorem after_2152 : noContinuation 19 [2, 1, 5, 2] = true := by
  decide +kernel

private theorem after_3152 : noContinuation 19 [3, 1, 5, 2] = true := by
  decide +kernel

private theorem after_4152 : noContinuation 19 [4, 1, 5, 2] = true := by
  decide +kernel

private theorem after_1352 : noContinuation 19 [1, 3, 5, 2] = true := by
  decide +kernel

private theorem after_2352 : noContinuation 19 [2, 3, 5, 2] = true := by
  decide +kernel

private theorem after_4352 : noContinuation 19 [4, 3, 5, 2] = true := by
  decide +kernel

private theorem after_1452 : noContinuation 19 [1, 4, 5, 2] = true := by
  decide +kernel

private theorem after_2452 : noContinuation 19 [2, 4, 5, 2] = true := by
  decide +kernel

private theorem after_3452 : noContinuation 19 [3, 4, 5, 2] = true := by
  decide +kernel

private theorem after_1213 : noContinuation 19 [1, 2, 1, 3] = true := by
  decide +kernel

private theorem after_4213 : noContinuation 19 [4, 2, 1, 3] = true := by
  decide +kernel

private theorem after_5213 : noContinuation 19 [5, 2, 1, 3] = true := by
  decide +kernel

private theorem after_1413 : noContinuation 19 [1, 4, 1, 3] = true := by
  decide +kernel

private theorem after_2413 : noContinuation 19 [2, 4, 1, 3] = true := by
  decide +kernel

private theorem after_5413 : noContinuation 19 [5, 4, 1, 3] = true := by
  decide +kernel

private theorem after_1513 : noContinuation 19 [1, 5, 1, 3] = true := by
  decide +kernel

private theorem after_2513 : noContinuation 19 [2, 5, 1, 3] = true := by
  decide +kernel

private theorem after_4513 : noContinuation 19 [4, 5, 1, 3] = true := by
  decide +kernel

private theorem after_4123 : noContinuation 19 [4, 1, 2, 3] = true := by
  decide +kernel

private theorem after_5123 : noContinuation 19 [5, 1, 2, 3] = true := by
  decide +kernel

private theorem after_1423 : noContinuation 19 [1, 4, 2, 3] = true := by
  decide +kernel

private theorem after_5423 : noContinuation 19 [5, 4, 2, 3] = true := by
  decide +kernel

private theorem after_1523 : noContinuation 19 [1, 5, 2, 3] = true := by
  decide +kernel

private theorem after_4523 : noContinuation 19 [4, 5, 2, 3] = true := by
  decide +kernel

private theorem after_2143 : noContinuation 19 [2, 1, 4, 3] = true := by
  decide +kernel

private theorem after_5143 : noContinuation 19 [5, 1, 4, 3] = true := by
  decide +kernel

private theorem after_1243 : noContinuation 19 [1, 2, 4, 3] = true := by
  decide +kernel

private theorem after_5243 : noContinuation 19 [5, 2, 4, 3] = true := by
  decide +kernel

private theorem after_1543 : noContinuation 19 [1, 5, 4, 3] = true := by
  decide +kernel

private theorem after_2543 : noContinuation 19 [2, 5, 4, 3] = true := by
  decide +kernel

private theorem after_2153 : noContinuation 19 [2, 1, 5, 3] = true := by
  decide +kernel

private theorem after_4153 : noContinuation 19 [4, 1, 5, 3] = true := by
  decide +kernel

private theorem after_1253 : noContinuation 19 [1, 2, 5, 3] = true := by
  decide +kernel

private theorem after_4253 : noContinuation 19 [4, 2, 5, 3] = true := by
  decide +kernel

private theorem after_1453 : noContinuation 19 [1, 4, 5, 3] = true := by
  decide +kernel

private theorem after_2453 : noContinuation 19 [2, 4, 5, 3] = true := by
  decide +kernel

private theorem after_1214 : noContinuation 19 [1, 2, 1, 4] = true := by
  decide +kernel

private theorem after_3214 : noContinuation 19 [3, 2, 1, 4] = true := by
  decide +kernel

private theorem after_5214 : noContinuation 19 [5, 2, 1, 4] = true := by
  decide +kernel

private theorem after_1314 : noContinuation 19 [1, 3, 1, 4] = true := by
  decide +kernel

private theorem after_2314 : noContinuation 19 [2, 3, 1, 4] = true := by
  decide +kernel

private theorem after_5314 : noContinuation 19 [5, 3, 1, 4] = true := by
  decide +kernel

private theorem after_1514 : noContinuation 19 [1, 5, 1, 4] = true := by
  decide +kernel

private theorem after_2514 : noContinuation 19 [2, 5, 1, 4] = true := by
  decide +kernel

private theorem after_3514 : noContinuation 19 [3, 5, 1, 4] = true := by
  decide +kernel

private theorem after_3124 : noContinuation 19 [3, 1, 2, 4] = true := by
  decide +kernel

private theorem after_5124 : noContinuation 19 [5, 1, 2, 4] = true := by
  decide +kernel

private theorem after_1324 : noContinuation 19 [1, 3, 2, 4] = true := by
  decide +kernel

private theorem after_5324 : noContinuation 19 [5, 3, 2, 4] = true := by
  decide +kernel

private theorem after_1524 : noContinuation 19 [1, 5, 2, 4] = true := by
  decide +kernel

private theorem after_3524 : noContinuation 19 [3, 5, 2, 4] = true := by
  decide +kernel

private theorem after_2134 : noContinuation 19 [2, 1, 3, 4] = true := by
  decide +kernel

private theorem after_5134 : noContinuation 19 [5, 1, 3, 4] = true := by
  decide +kernel

private theorem after_1234 : noContinuation 19 [1, 2, 3, 4] = true := by
  decide +kernel

private theorem after_5234 : noContinuation 19 [5, 2, 3, 4] = true := by
  decide +kernel

private theorem after_1534 : noContinuation 19 [1, 5, 3, 4] = true := by
  decide +kernel

private theorem after_2534 : noContinuation 19 [2, 5, 3, 4] = true := by
  decide +kernel

private theorem after_2154 : noContinuation 19 [2, 1, 5, 4] = true := by
  decide +kernel

private theorem after_3154 : noContinuation 19 [3, 1, 5, 4] = true := by
  decide +kernel

private theorem after_1254 : noContinuation 19 [1, 2, 5, 4] = true := by
  decide +kernel

private theorem after_3254 : noContinuation 19 [3, 2, 5, 4] = true := by
  decide +kernel

private theorem after_1354 : noContinuation 19 [1, 3, 5, 4] = true := by
  decide +kernel

private theorem after_2354 : noContinuation 19 [2, 3, 5, 4] = true := by
  decide +kernel

private theorem after_1215 : noContinuation 19 [1, 2, 1, 5] = true := by
  decide +kernel

private theorem after_3215 : noContinuation 19 [3, 2, 1, 5] = true := by
  decide +kernel

private theorem after_4215 : noContinuation 19 [4, 2, 1, 5] = true := by
  decide +kernel

private theorem after_1315 : noContinuation 19 [1, 3, 1, 5] = true := by
  decide +kernel

private theorem after_2315 : noContinuation 19 [2, 3, 1, 5] = true := by
  decide +kernel

private theorem after_4315 : noContinuation 19 [4, 3, 1, 5] = true := by
  decide +kernel

private theorem after_1415 : noContinuation 19 [1, 4, 1, 5] = true := by
  decide +kernel

private theorem after_2415 : noContinuation 19 [2, 4, 1, 5] = true := by
  decide +kernel

private theorem after_3415 : noContinuation 19 [3, 4, 1, 5] = true := by
  decide +kernel

private theorem after_3125 : noContinuation 19 [3, 1, 2, 5] = true := by
  decide +kernel

private theorem after_4125 : noContinuation 19 [4, 1, 2, 5] = true := by
  decide +kernel

private theorem after_1325 : noContinuation 19 [1, 3, 2, 5] = true := by
  decide +kernel

private theorem after_4325 : noContinuation 19 [4, 3, 2, 5] = true := by
  decide +kernel

private theorem after_1425 : noContinuation 19 [1, 4, 2, 5] = true := by
  decide +kernel

private theorem after_3425 : noContinuation 19 [3, 4, 2, 5] = true := by
  decide +kernel

private theorem after_2135 : noContinuation 19 [2, 1, 3, 5] = true := by
  decide +kernel

private theorem after_4135 : noContinuation 19 [4, 1, 3, 5] = true := by
  decide +kernel

private theorem after_1235 : noContinuation 19 [1, 2, 3, 5] = true := by
  decide +kernel

private theorem after_4235 : noContinuation 19 [4, 2, 3, 5] = true := by
  decide +kernel

private theorem after_1435 : noContinuation 19 [1, 4, 3, 5] = true := by
  decide +kernel

private theorem after_2435 : noContinuation 19 [2, 4, 3, 5] = true := by
  decide +kernel

private theorem after_2145 : noContinuation 19 [2, 1, 4, 5] = true := by
  decide +kernel

private theorem after_3145 : noContinuation 19 [3, 1, 4, 5] = true := by
  decide +kernel

private theorem after_1245 : noContinuation 19 [1, 2, 4, 5] = true := by
  decide +kernel

private theorem after_3245 : noContinuation 19 [3, 2, 4, 5] = true := by
  decide +kernel

private theorem after_1345 : noContinuation 19 [1, 3, 4, 5] = true := by
  decide +kernel

private theorem after_2345 : noContinuation 19 [2, 3, 4, 5] = true := by
  decide +kernel

theorem finiteObstruction : noContinuation 23 [] = true := by
  apply from_frontier (n := 19) 4 []
  rw [frontier_four]
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3121
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4121
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5121
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1321
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4321
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5321
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1421
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3421
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5421
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1521
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3521
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4521
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2131
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4131
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5131
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1231
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4231
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5231
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1431
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2431
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5431
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1531
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2531
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4531
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2141
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3141
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5141
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1241
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3241
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5241
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1341
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2341
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5341
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1541
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2541
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3541
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2151
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3151
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4151
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1251
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3251
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4251
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1351
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2351
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4351
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1451
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2451
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3451
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1312
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2312
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4312
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5312
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1412
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2412
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3412
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5412
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1512
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2512
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3512
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4512
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2132
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4132
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5132
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1432
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2432
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5432
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1532
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2532
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4532
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2142
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3142
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5142
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1342
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2342
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5342
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1542
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2542
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3542
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2152
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3152
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4152
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1352
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2352
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4352
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1452
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2452
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3452
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1213
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4213
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5213
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1413
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2413
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5413
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1513
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2513
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4513
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4123
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5123
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1423
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5423
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1523
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4523
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2143
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5143
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1243
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5243
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1543
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2543
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2153
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4153
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1253
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4253
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1453
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2453
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1214
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3214
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5214
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1314
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2314
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5314
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1514
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2514
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3514
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3124
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5124
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1324
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5324
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1524
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3524
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2134
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5134
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1234
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_5234
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1534
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2534
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2154
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3154
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1254
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3254
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1354
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2354
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1215
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3215
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4215
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1315
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2315
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4315
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1415
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2415
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3415
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3125
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4125
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1325
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4325
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1425
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3425
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2135
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4135
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1235
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_4235
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1435
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2435
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2145
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3145
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1245
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_3245
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_1345
  rcases List.mem_cons.mp hq with rfl | hq
  · exact after_2345
  exact (List.not_mem_nil hq).elim

end PackingSeven
