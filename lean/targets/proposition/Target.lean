import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d N : ℕ), 2 ≤ d → 1 ≤ N → N ≤ d + 1 →
    let overlap : (Fin d → ℂ) → (Fin d → ℂ) → ℂ :=
      fun u v => Finset.sum Finset.univ (fun j : Fin d => star (u j) * v j)
    (∃ bases : Fin N → Fin d → Fin d → ℂ,
      (∀ (a : Fin N) (i j : Fin d),
        overlap (bases a i) (bases a j) = (if i = j then 1 else 0)) ∧
      (∀ (a b : Fin N), a ≠ b → ∀ i j : Fin d,
        Complex.normSq (overlap (bases a i) (bases b j)) = 1 / (d : ℝ))) →
    let m := if N = d + 1 then N else N + 1
    let weight : Fin m → ℝ :=
      fun i => if i.val < N then 1 else (d : ℝ) + 1 - (N : ℝ)
    ∀ order : Equiv.Perm (Fin m),
      let orderedChannel : (Fin m → ℝ) → Prop := fun x =>
        let weightedSum := Finset.sum Finset.univ (fun i : Fin m => weight (order i) * x i)
        (-1 : ℝ) / ((d : ℝ) - 1) ≤ weightedSum ∧
          (∀ i : Fin m, weightedSum ≤ 1 + (d : ℝ) * x i) ∧ Monotone x
      ∃ lower upper : (k : Fin m) → List (ℝ × (Fin k.val → ℝ)),
        (∀ k : Fin m, lower k ≠ [] ∧ upper k ≠ []) ∧
        ∀ (k : Fin m) (earlier : Fin k.val → ℝ),
          let extendsEarlier : (Fin m → ℝ) → Prop := fun x =>
            ∀ j : Fin k.val, x ⟨j.val, lt_trans j.isLt k.isLt⟩ = earlier j
          (∃ x : Fin m → ℝ, orderedChannel x ∧ extendsEarlier x) →
          ∀ z : ℝ,
            (∃ x : Fin m → ℝ, orderedChannel x ∧ extendsEarlier x ∧ x k = z) ↔
              (∀ bound : ℝ × (Fin k.val → ℝ), bound ∈ lower k →
                bound.1 + Finset.sum Finset.univ
                  (fun j : Fin k.val => bound.2 j * earlier j) ≤ z) ∧
              (∀ bound : ℝ × (Fin k.val → ℝ), bound ∈ upper k →
                z ≤ bound.1 + Finset.sum Finset.univ
                  (fun j : Fin k.val => bound.2 j * earlier j))
