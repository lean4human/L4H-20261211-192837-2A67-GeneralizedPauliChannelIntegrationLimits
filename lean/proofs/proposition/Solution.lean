import Target

open Finset

private abbrev FMIneq (r : ℕ) := ℝ × (Fin r → ℝ)

private def fmEval {r : ℕ} (I : FMIneq r) (x : Fin r → ℝ) : ℝ :=
  I.1 + ∑ j : Fin r, I.2 j * x j

private def fmSat {r : ℕ} (L : List (FMIneq r)) (x : Fin r → ℝ) : Prop :=
  ∀ I ∈ L, fmEval I x ≤ 0

private def fmInit {r : ℕ} (I : FMIneq (r + 1)) : FMIneq r :=
  (I.1, fun j => I.2 j.castSucc)

private noncomputable def fmLowerOf {r : ℕ} (I : FMIneq (r + 1)) : FMIneq r :=
  (I.1 / -(I.2 (Fin.last r)), fun j => I.2 j.castSucc / -(I.2 (Fin.last r)))

private noncomputable def fmUpperOf {r : ℕ} (I : FMIneq (r + 1)) : FMIneq r :=
  (-(I.1 / I.2 (Fin.last r)), fun j => -(I.2 j.castSucc / I.2 (Fin.last r)))

private noncomputable def fmLowers {r : ℕ} (L : List (FMIneq (r + 1))) : List (FMIneq r) :=
  (L.filter (fun I => decide (I.2 (Fin.last r) < 0))).map fmLowerOf

private noncomputable def fmUppers {r : ℕ} (L : List (FMIneq (r + 1))) : List (FMIneq r) :=
  (L.filter (fun I => decide (0 < I.2 (Fin.last r)))).map fmUpperOf

private noncomputable def fmZeros {r : ℕ} (L : List (FMIneq (r + 1))) : List (FMIneq r) :=
  (L.filter (fun I => decide (I.2 (Fin.last r) = 0))).map fmInit

private noncomputable def fmElimOne {r : ℕ} (L : List (FMIneq (r + 1))) : List (FMIneq r) :=
  fmZeros L ++
    (fmLowers L).flatMap (fun lb =>
      (fmUppers L).map (fun ub => (lb.1 - ub.1, fun j => lb.2 j - ub.2 j)))

private lemma fmEval_snoc {r : ℕ} (I : FMIneq (r + 1)) (y : Fin r → ℝ) (z : ℝ) :
    fmEval I (Fin.snoc y z) = fmEval (fmInit I) y + I.2 (Fin.last r) * z := by
  unfold fmEval fmInit
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

private lemma fmSat_snoc_iff {r : ℕ} (L : List (FMIneq (r + 1))) (y : Fin r → ℝ) (z : ℝ) :
    fmSat L (Fin.snoc y z) ↔
      fmSat (fmZeros L) y ∧
      (∀ lb ∈ fmLowers L, fmEval lb y ≤ z) ∧
      (∀ ub ∈ fmUppers L, z ≤ fmEval ub y) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro I hI
      rcases List.mem_map.mp hI with ⟨J, hJ, rfl⟩
      rcases List.mem_filter.mp hJ with ⟨hJL, hJz⟩
      have h0 : J.2 (Fin.last r) = 0 := of_decide_eq_true hJz
      have hsat := h J hJL
      rw [fmEval_snoc, h0, zero_mul, add_zero] at hsat
      exact hsat
    · intro lb hlb
      rcases List.mem_map.mp hlb with ⟨J, hJ, rfl⟩
      rcases List.mem_filter.mp hJ with ⟨hJL, hJn⟩
      have hneg : J.2 (Fin.last r) < 0 := of_decide_eq_true hJn
      have hpos : 0 < -(J.2 (Fin.last r)) := by linarith
      have hsat := h J hJL
      rw [fmEval_snoc] at hsat
      dsimp only [fmLowerOf, fmEval, fmInit] at hsat ⊢
      have hsum : ∑ j : Fin r, J.2 j.castSucc / -(J.2 (Fin.last r)) * y j =
          (∑ j : Fin r, J.2 j.castSucc * y j) / -(J.2 (Fin.last r)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum, ← add_div, div_le_iff₀ hpos]
      linarith
    · intro ub hub
      rcases List.mem_map.mp hub with ⟨J, hJ, rfl⟩
      rcases List.mem_filter.mp hJ with ⟨hJL, hJp⟩
      have hpos : 0 < J.2 (Fin.last r) := of_decide_eq_true hJp
      have hsat := h J hJL
      rw [fmEval_snoc] at hsat
      dsimp only [fmUpperOf, fmEval, fmInit] at hsat ⊢
      have hsum : ∑ j : Fin r, -(J.2 j.castSucc / J.2 (Fin.last r)) * y j =
          -((∑ j : Fin r, J.2 j.castSucc * y j) / J.2 (Fin.last r)) := by
        rw [Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum, ← neg_add, ← add_div, ← neg_div, le_div_iff₀ hpos]
      linarith
  · rintro ⟨hZ, hL, hU⟩ J hJL
    rw [fmEval_snoc]
    rcases lt_trichotomy (J.2 (Fin.last r)) 0 with hneg | hzero | hpos
    · have hmem : fmLowerOf J ∈ fmLowers L :=
        List.mem_map.mpr ⟨J, List.mem_filter.mpr ⟨hJL, decide_eq_true hneg⟩, rfl⟩
      have hlb := hL (fmLowerOf J) hmem
      have hpos' : 0 < -(J.2 (Fin.last r)) := by linarith
      dsimp only [fmLowerOf, fmEval, fmInit] at hlb ⊢
      have hsum : ∑ j : Fin r, J.2 j.castSucc / -(J.2 (Fin.last r)) * y j =
          (∑ j : Fin r, J.2 j.castSucc * y j) / -(J.2 (Fin.last r)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum, ← add_div, div_le_iff₀ hpos'] at hlb
      linarith
    · have hmem : fmInit J ∈ fmZeros L :=
        List.mem_map.mpr ⟨J, List.mem_filter.mpr ⟨hJL, decide_eq_true hzero⟩, rfl⟩
      have hz := hZ (fmInit J) hmem
      rw [hzero, zero_mul, add_zero]
      exact hz
    · have hmem : fmUpperOf J ∈ fmUppers L :=
        List.mem_map.mpr ⟨J, List.mem_filter.mpr ⟨hJL, decide_eq_true hpos⟩, rfl⟩
      have hub := hU (fmUpperOf J) hmem
      dsimp only [fmUpperOf, fmEval, fmInit] at hub ⊢
      have hsum : ∑ j : Fin r, -(J.2 j.castSucc / J.2 (Fin.last r)) * y j =
          -((∑ j : Fin r, J.2 j.castSucc * y j) / J.2 (Fin.last r)) := by
        rw [Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum, ← neg_add, ← add_div, ← neg_div, le_div_iff₀ hpos] at hub
      linarith

private lemma list_max_exists {α : Type*} (l : List α) (hl : l ≠ []) (f : α → ℝ) :
    ∃ a ∈ l, ∀ b ∈ l, f b ≤ f a := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, by simp, fun b hb => by simp at hb; rw [hb]⟩
    | cons y ys =>
      obtain ⟨a, ha, hmax⟩ := ih (by simp)
      by_cases h : f x ≤ f a
      · exact ⟨a, List.mem_cons_of_mem x ha, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact h
          · exact hmax b hb'⟩
      · exact ⟨x, List.mem_cons_self, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact le_rfl
          · exact le_trans (hmax b hb') (le_of_not_ge h)⟩

private lemma list_min_exists {α : Type*} (l : List α) (hl : l ≠ []) (f : α → ℝ) :
    ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b := by
  obtain ⟨a, ha, hmax⟩ := list_max_exists l hl (fun x => -f x)
  exact ⟨a, ha, fun b hb => by linarith [hmax b hb]⟩

private lemma fmElimOne_iff {r : ℕ} (L : List (FMIneq (r + 1))) (y : Fin r → ℝ) :
    (∃ z : ℝ, fmSat L (Fin.snoc y z)) ↔ fmSat (fmElimOne L) y := by
  constructor
  · rintro ⟨z, hz⟩
    rw [fmSat_snoc_iff] at hz
    rcases hz with ⟨hZ, hL, hU⟩
    intro I hI
    rw [fmElimOne, List.mem_append] at hI
    rcases hI with hIZ | hILU
    · exact hZ I hIZ
    · rcases List.mem_flatMap.mp hILU with ⟨lb, hlb, hIU⟩
      rcases List.mem_map.mp hIU with ⟨ub, hub, rfl⟩
      have h1 := hL lb hlb
      have h2 := hU ub hub
      dsimp only [fmEval] at h1 h2 ⊢
      have hsub : ∑ j : Fin r, (lb.2 j - ub.2 j) * y j =
          (∑ j : Fin r, lb.2 j * y j) - ∑ j : Fin r, ub.2 j * y j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsub]
      linarith
  · intro h
    have hZ : fmSat (fmZeros L) y := fun I hI =>
      h I (List.mem_append_left _ hI)
    have hLU : ∀ lb ∈ fmLowers L, ∀ ub ∈ fmUppers L, fmEval lb y ≤ fmEval ub y := by
      intro lb hlb ub hub
      let I : FMIneq r := (lb.1 - ub.1, fun j => lb.2 j - ub.2 j)
      have hmem : I ∈ fmElimOne L :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_map.mpr ⟨ub, hub, rfl⟩⟩)
      have hsat := h I hmem
      dsimp only [fmEval, I] at hsat ⊢
      have hsub : ∑ j : Fin r, (lb.2 j - ub.2 j) * y j =
          (∑ j : Fin r, lb.2 j * y j) - ∑ j : Fin r, ub.2 j * y j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsub] at hsat
      linarith
    by_cases hLne : fmLowers L = []
    · by_cases hUne : fmUppers L = []
      · refine ⟨0, (fmSat_snoc_iff L y 0).mpr ⟨hZ, ?_, ?_⟩⟩
        · intro lb hlb; rw [hLne] at hlb; cases hlb
        · intro ub hub; rw [hUne] at hub; cases hub
      · obtain ⟨ub0, hub0, hmin⟩ := list_min_exists (fmUppers L) hUne (fun ub => fmEval ub y)
        refine ⟨fmEval ub0 y, (fmSat_snoc_iff L y (fmEval ub0 y)).mpr ⟨hZ, ?_, hmin⟩⟩
        intro lb hlb; rw [hLne] at hlb; cases hlb
    · obtain ⟨lb0, hlb0, hmax⟩ := list_max_exists (fmLowers L) hLne (fun lb => fmEval lb y)
      refine ⟨fmEval lb0 y, (fmSat_snoc_iff L y (fmEval lb0 y)).mpr ⟨hZ, hmax, ?_⟩⟩
      intro ub hub
      exact hLU lb0 hlb0 ub hub

private noncomputable def fmElimSteps (r : ℕ) : (s : ℕ) → List (FMIneq (r + s)) → List (FMIneq r)
  | 0, L => L
  | s + 1, L => fmElimSteps r s (fmElimOne L)

private lemma fmElimSteps_iff (r s : ℕ) (L : List (FMIneq (r + s))) (y : Fin r → ℝ) :
    (∃ x : Fin (r + s) → ℝ, fmSat L x ∧ ∀ j : Fin r, x ⟨j.val, by omega⟩ = y j) ↔
      fmSat (fmElimSteps r s L) y := by
  induction s with
  | zero =>
    simp only [fmElimSteps]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have : x = y := funext fun j => hxy j
      rwa [← this]
    · intro hy
      exact ⟨y, hy, fun _ => rfl⟩
  | succ s ih =>
    simp only [fmElimSteps]
    rw [← ih (fmElimOne L)]
    constructor
    · rintro ⟨x, hx, hxy⟩
      let xinit : Fin (r + s) → ℝ := fun i => x i.castSucc
      refine ⟨xinit, (fmElimOne_iff L xinit).mp ⟨x (Fin.last (r + s)), ?_⟩, fun j => hxy j⟩
      have hsnoc : Fin.snoc xinit (x (Fin.last (r + s))) = x := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp [xinit]
      rwa [hsnoc]
    · rintro ⟨xinit, hxinit, hxy⟩
      obtain ⟨z, hz⟩ := (fmElimOne_iff L xinit).mpr hxinit
      refine ⟨Fin.snoc xinit z, hz, fun j => ?_⟩
      have hj : (⟨j.val, by omega⟩ : Fin (r + s + 1)) =
          (⟨j.val, by omega⟩ : Fin (r + s)).castSucc := rfl
      rw [hj, Fin.snoc_castSucc]
      exact hxy j

private lemma fmElimSteps_preserves_box (r s : ℕ) (L : List (FMIneq (r + s)))
    (c : ℝ) (j : Fin r) (a : ℝ)
    (hmem : (c, fun i : Fin (r + s) => if i.val = j.val then a else 0) ∈ L) :
    (c, fun i : Fin r => if i.val = j.val then a else 0) ∈ fmElimSteps r s L := by
  induction s with
  | zero => exact hmem
  | succ s ih =>
    simp only [fmElimSteps]
    apply ih (fmElimOne L)
    have h0 : (fun i : Fin (r + s + 1) => if i.val = j.val then a else 0) (Fin.last (r + s)) = 0 := by
      simp only [Fin.val_last]
      exact ite_eq_right_iff.mpr (fun h => by omega)
    exact List.mem_append_left _
      (List.mem_map.mpr ⟨(c, fun i : Fin (r + s + 1) => if i.val = j.val then a else 0),
        List.mem_filter.mpr ⟨hmem, decide_eq_true h0⟩, rfl⟩)

private def castIneq {m n : ℕ} (h : m = n) (I : FMIneq m) : FMIneq n :=
  (I.1, fun i => I.2 (Fin.cast h.symm i))

private lemma fmEval_castIneq {m n : ℕ} (h : m = n) (I : FMIneq m) (x : Fin n → ℝ) :
    fmEval (castIneq h I) x = fmEval I (x ∘ Fin.cast h) := by
  subst h
  rfl

private noncomputable def buildOrderedChannelIneqs {m : ℕ} (d : ℕ) (w : Fin m → ℝ) : List (FMIneq m) :=
  let B : ℝ := 2 * ((d : ℝ) + 1)
  -- 1. -1/(d-1) ≤ ∑ w_i x_i  <=>  (-1/(d-1)) + ∑ (-w_i) x_i ≤ 0
  let ineqLB : FMIneq m := (-1 / ((d : ℝ) - 1), fun i => -(w i))
  -- 2. For each k : Fin m, ∑ w_i x_i ≤ 1 + d * x_k <=> (-1) + ∑ (w_i - (if i=k then d else 0)) x_i ≤ 0
  let ineqUpper : List (FMIneq m) :=
    (List.finRange m).map fun k =>
      (-1, fun i => w i - if i = k then (d : ℝ) else 0)
  -- 3. Monotone: for each i, j with i < j, x_i - x_j ≤ 0
  let ineqMono : List (FMIneq m) :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).filterMap fun j =>
        if i < j then some (0, fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0))
        else none
  -- 4. Box bounds: -B ≤ x_j (<=> -B + (-1)*x_j ≤ 0) and x_j ≤ B (<=> -B + 1*x_j ≤ 0)
  let ineqBoxLo : List (FMIneq m) :=
    (List.finRange m).map fun j => (-B, fun i => if i.val = j.val then -1 else 0)
  let ineqBoxHi : List (FMIneq m) :=
    (List.finRange m).map fun j => (-B, fun i => if i.val = j.val then 1 else 0)
  ineqLB :: (ineqUpper ++ ineqMono ++ ineqBoxLo ++ ineqBoxHi)

private lemma buildOrderedChannelIneqs_iff {m : ℕ} (d : ℕ) (hd : 2 ≤ d)
    (w : Fin m → ℝ) (hw1 : ∀ i, 1 ≤ w i) (hwsum : ∑ i, w i = (d : ℝ) + 1) (x : Fin m → ℝ) :
    fmSat (buildOrderedChannelIneqs d w) x ↔
      (-1 : ℝ) / ((d : ℝ) - 1) ≤ ∑ i, w i * x i ∧
      (∀ i : Fin m, ∑ j, w j * x j ≤ 1 + (d : ℝ) * x i) ∧
      Monotone x := by
  have hDpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hDm1pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hDm1ne : (d : ℝ) - 1 ≠ 0 := ne_of_gt hDm1pos
  let B : ℝ := 2 * ((d : ℝ) + 1)
  constructor
  · intro hsat
    refine ⟨?_, ?_, ?_⟩
    · have h := hsat (-1 / ((d : ℝ) - 1), fun i => -(w i)) (by simp [buildOrderedChannelIneqs])
      dsimp only [fmEval] at h
      have hneg : ∑ j : Fin m, -w j * x j = -(∑ j : Fin m, w j * x j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    · intro k
      have hmem : (-1, fun i => w i - if i = k then (d : ℝ) else 0) ∈ buildOrderedChannelIneqs d w := by
        simp only [buildOrderedChannelIneqs, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_finRange, true_and]
        right; left; left; left; exact ⟨k, rfl⟩
      have h := hsat _ hmem
      dsimp only [fmEval] at h
      have hsum : ∑ i : Fin m, (w i - if i = k then (d : ℝ) else 0) * x i =
          (∑ i : Fin m, w i * x i) - (d : ℝ) * x k := by
        have h1 : ∀ i : Fin m, (w i - if i = k then (d : ℝ) else 0) * x i =
            w i * x i - (if i = k then (d : ℝ) * x k else 0) := by
          intro i; split_ifs with hi <;> subst_vars <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      linarith
    · intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hmem : (0, fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)) ∈
            buildOrderedChannelIneqs d w := by
          simp only [buildOrderedChannelIneqs, List.mem_cons, List.mem_append]
          right; left; left; right
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [hlt]⟩⟩
        have h := hsat _ hmem
        dsimp only [fmEval] at h
        have hsum : ∑ l : Fin m, ((if l = i then (1 : ℝ) else 0) - (if l = j then 1 else 0)) * x l =
            x i - x j := by
          have h1 : ∀ l : Fin m, ((if l = i then (1 : ℝ) else 0) - (if l = j then 1 else 0)) * x l =
              (if l = i then x i else 0) - (if l = j then x j else 0) := by
            intro l; split_ifs <;> subst_vars <;> ring
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        linarith
  · rintro ⟨hlb, hxi, hmono⟩
    -- Prove box bounds from hlb, hxi, hw1, hwsum
    have hxlo : ∀ j : Fin m, -1 / ((d : ℝ) - 1) ≤ x j := by
      intro j
      have hj := hxi j
      have h1 : -1 / ((d : ℝ) - 1) ≤ 1 + (d : ℝ) * x j := le_trans hlb hj
      have h2 : -((d : ℝ) / ((d : ℝ) - 1)) ≤ (d : ℝ) * x j := by
        have : -1 / ((d : ℝ) - 1) - 1 = -((d : ℝ) / ((d : ℝ) - 1)) := by field_simp [hDm1ne]; ring
        linarith
      have h3 : (d : ℝ) * (-1 / ((d : ℝ) - 1)) ≤ (d : ℝ) * x j := by
        have : (d : ℝ) * (-1 / ((d : ℝ) - 1)) = -((d : ℝ) / ((d : ℝ) - 1)) := by ring
        linarith
      exact le_of_mul_le_mul_left h3 hDpos
    have hWub : ∑ i, w i * x i ≤ (d : ℝ) + 1 := by
      have hmul : ∀ i : Fin m, w i * (∑ j, w j * x j) ≤ w i * (1 + (d : ℝ) * x i) := fun i =>
        mul_le_mul_of_nonneg_left (hxi i) (by linarith [hw1 i])
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmul i)
      rw [← Finset.sum_mul, hwsum] at hsum
      have hR : ∑ i : Fin m, w i * (1 + (d : ℝ) * x i) =
          ((d : ℝ) + 1) + (d : ℝ) * (∑ i : Fin m, w i * x i) := by
        have h1 : ∀ i : Fin m, w i * (1 + (d : ℝ) * x i) = w i + (d : ℝ) * (w i * x i) := fun i => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hwsum]
      linarith
    have hxhi : ∀ j : Fin m, x j ≤ B := by
      intro j
      have hpos_sum : ∑ i ∈ Finset.univ.erase j, w i * (-1 / ((d : ℝ) - 1)) ≤
          ∑ i ∈ Finset.univ.erase j, w i * x i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxlo i) (by linarith [hw1 i])
      have hsplit : ∑ i : Fin m, w i * x i = w j * x j + ∑ i ∈ Finset.univ.erase j, w i * x i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hw_erase_le : ∑ i ∈ Finset.univ.erase j, w i ≤ (d : ℝ) + 1 := by
        have : ∑ i ∈ Finset.univ.erase j, w i ≤ ∑ i : Fin m, w i :=
          Finset.sum_le_univ_sum_of_nonneg fun i => by linarith [hw1 i]
        linarith
      have hlow_erase : -((d : ℝ) + 1) ≤ ∑ i ∈ Finset.univ.erase j, w i * (-1 / ((d : ℝ) - 1)) := by
        rw [← Finset.sum_mul]
        have h1 : (-1 : ℝ) ≤ -1 / ((d : ℝ) - 1) := by
          rw [le_div_iff₀ hDm1pos]
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have hw_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j, w i :=
          Finset.sum_nonneg fun i _ => by linarith [hw1 i]
        nlinarith
      have hwx : w j * x j ≤ B := by dsimp [B]; linarith
      have hwj : 1 ≤ w j := hw1 j
      have hBpos : 0 ≤ B := by dsimp [B]; positivity
      by_cases hxj : 0 ≤ x j
      · nlinarith
      · linarith
    intro I hI
    simp only [buildOrderedChannelIneqs, List.mem_cons, List.mem_append] at hI
    rcases hI with rfl | (((hUp | hMo) | hLo) | hHi)
    · dsimp only [fmEval]
      have hneg : ∑ j : Fin m, -w j * x j = -(∑ j : Fin m, w j * x j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    · rcases List.mem_map.mp hUp with ⟨k, _, rfl⟩
      dsimp only [fmEval]
      have hsum : ∑ i : Fin m, (w i - if i = k then (d : ℝ) else 0) * x i =
          (∑ i : Fin m, w i * x i) - (d : ℝ) * x k := by
        have h1 : ∀ i : Fin m, (w i - if i = k then (d : ℝ) else 0) * x i =
            w i * x i - (if i = k then (d : ℝ) * x k else 0) := by
          intro i; split_ifs with hi <;> subst_vars <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      linarith [hxi k]
    · rcases List.mem_flatMap.mp hMo with ⟨i, _, hMo2⟩
      rcases List.mem_filterMap.mp hMo2 with ⟨j, _, hMo3⟩
      split_ifs at hMo3 with hlt
      injection hMo3 with hIeq
      subst hIeq
      dsimp only [fmEval]
      have hsum : ∑ l : Fin m, ((if l = i then (1 : ℝ) else 0) - (if l = j then 1 else 0)) * x l =
          x i - x j := by
        have h1 : ∀ l : Fin m, ((if l = i then (1 : ℝ) else 0) - (if l = j then 1 else 0)) * x l =
            (if l = i then x i else 0) - (if l = j then x j else 0) := by
          intro l; split_ifs <;> subst_vars <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      linarith [hmono (le_of_lt hlt)]
    · rcases List.mem_map.mp hLo with ⟨j, _, rfl⟩
      dsimp only [fmEval]
      have hsum : ∑ i : Fin m, (if i.val = j.val then (-1 : ℝ) else 0) * x i = -x j := by
        have h1 : ∀ i : Fin m, (if i.val = j.val then (-1 : ℝ) else 0) * x i =
            if i = j then -x j else 0 := by
          intro i
          by_cases h : i = j
          · subst h; simp
          · have h' : i.val ≠ j.val := fun hv => h (Fin.ext hv)
            simp [h, h']
        simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h1 : -B ≤ -1 / ((d : ℝ) - 1) := by
        dsimp [B]
        have hge : (-1 : ℝ) ≤ -1 / ((d : ℝ) - 1) := by
          rw [le_div_iff₀ hDm1pos]
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        linarith
      linarith [hxlo j]
    · rcases List.mem_map.mp hHi with ⟨j, _, rfl⟩
      dsimp only [fmEval]
      have hsum : ∑ i : Fin m, (if i.val = j.val then (1 : ℝ) else 0) * x i = x j := by
        have h1 : ∀ i : Fin m, (if i.val = j.val then (1 : ℝ) else 0) * x i =
            if i = j then x j else 0 := by
          intro i
          by_cases h : i = j
          · subst h; simp
          · have h' : i.val ≠ j.val := fun hv => h (Fin.ext hv)
            simp [h, h']
        simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      linarith [hxhi j]


private lemma fmSat_castIneq_map {m n : ℕ} (h : m = n) (L : List (FMIneq m)) (x : Fin n → ℝ) :
    fmSat (L.map (castIneq h)) x ↔ fmSat L (x ∘ Fin.cast h) := by
  constructor
  · intro hsat I hI
    have := hsat (castIneq h I) (List.mem_map.mpr ⟨I, hI, rfl⟩)
    rwa [fmEval_castIneq] at this
  · intro hsat J hJ
    rcases List.mem_map.mp hJ with ⟨I, hI, rfl⟩
    rw [fmEval_castIneq]
    exact hsat I hI

private lemma fm_exists_prefix_snoc {m : ℕ} (L : List (FMIneq m)) (k : Fin m)
    (hm : m = (k.val + 1) + (m - (k.val + 1)))
    (earlier : Fin k.val → ℝ) (z : ℝ) :
    (∃ x : Fin m → ℝ, fmSat L x ∧
      (∀ j : Fin k.val, x ⟨j.val, lt_trans j.isLt k.isLt⟩ = earlier j) ∧ x k = z) ↔
    fmSat (fmElimSteps (k.val + 1) (m - (k.val + 1)) (L.map (castIneq hm))) (Fin.snoc earlier z) := by
  rw [← fmElimSteps_iff (k.val + 1) (m - (k.val + 1)) (L.map (castIneq hm)) (Fin.snoc earlier z)]
  constructor
  · rintro ⟨x, hx, hearl, hxk⟩
    refine ⟨x ∘ Fin.cast hm.symm, (fmSat_castIneq_map hm L _).mpr ?_, ?_⟩
    · convert hx using 1
      ext i; simp
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last, Function.comp_apply, Fin.cast_mk, Fin.val_last]
        convert hxk
      · simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.cast_mk, Fin.val_castSucc]
        exact hearl i
  · rintro ⟨x, hx, hprefix⟩
    refine ⟨x ∘ Fin.cast hm, (fmSat_castIneq_map hm L x).mp hx, ?_, ?_⟩
    · intro j
      have := hprefix j.castSucc
      simp only [Fin.snoc_castSucc, Fin.val_castSucc] at this
      exact this
    · have := hprefix (Fin.last k.val)
      simp only [Fin.snoc_last, Fin.val_last] at this
      exact this

theorem wishpool_solution : wishpool_target_prop := by
  intro d N hd hN1 hNd
  dsimp only
  intro _ order
  let m : ℕ := if N = d + 1 then N else N + 1
  let weight : Fin m → ℝ := fun i => if i.val < N then 1 else (d : ℝ) + 1 - (N : ℝ)
  let w : Fin m → ℝ := fun i => weight (order i)
  have hw1 : ∀ i : Fin m, 1 ≤ w i := by
    intro i
    dsimp only [w, weight]
    by_cases hi : (order i).val < N
    · simp [hi]
    · simp [hi]
      have hlt : N < d + 1 := by
        by_contra hge
        have heq : N = d + 1 := by omega
        have hm_eq : m = N := by dsimp [m]; simp [heq]
        have := (order i).isLt
        omega
      have : (N : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast hlt
      linarith
  have hwsum : ∑ i : Fin m, w i = (d : ℝ) + 1 := by
    have hperm : ∑ i : Fin m, weight (order i) = ∑ i : Fin m, weight i :=
      Equiv.sum_comp order weight
    rw [show (∑ i : Fin m, w i) = ∑ i : Fin m, weight (order i) from rfl, hperm]
    by_cases hEq : N = d + 1
    · have hm_eq : m = d + 1 := by dsimp [m]; simp [hEq]
      have h1 : ∀ i : Fin m, weight i = 1 := by
        intro i; dsimp [weight]; simp [show i.val < N by omega]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        hm_eq]
      push_cast; ring
    · have hm_eq : m = N + 1 := by dsimp [m]; simp [hEq]
      have hsplit : ∑ i : Fin m, weight i =
          ∑ i : Fin (N + 1), weight (Fin.cast hm_eq.symm i) := by
        exact (Equiv.sum_comp (finCongr hm_eq.symm) weight).symm
      rw [hsplit, Fin.sum_univ_castSucc]
      have hinit : ∀ i : Fin N, weight (Fin.cast hm_eq.symm i.castSucc) = 1 := by
        intro i; dsimp [weight]; simp [i.isLt]
      have hlast : weight (Fin.cast hm_eq.symm (Fin.last N)) = (d : ℝ) + 1 - (N : ℝ) := by
        dsimp [weight]; simp
      simp_rw [hinit, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      ring
  let L₀ : List (FMIneq m) := buildOrderedChannelIneqs d w
  let Lk : (k : Fin m) → List (FMIneq (k.val + 1)) := fun k =>
    fmElimSteps (k.val + 1) (m - (k.val + 1)) (L₀.map (castIneq (by omega : m = (k.val + 1) + (m - (k.val + 1)))))
  refine ⟨fun k => fmLowers (Lk k), fun k => fmUppers (Lk k), ?_, ?_⟩
  · intro k
    let B : ℝ := 2 * ((d : ℝ) + 1)
    have hm : m = (k.val + 1) + (m - (k.val + 1)) := by omega
    have hLo0 : (-B, fun i : Fin m => if i.val = k.val then (-1 : ℝ) else 0) ∈ L₀ := by
      simp only [L₀, buildOrderedChannelIneqs, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_finRange, true_and]
      right; left; right; exact ⟨k, rfl⟩
    have hHi0 : (-B, fun i : Fin m => if i.val = k.val then (1 : ℝ) else 0) ∈ L₀ := by
      simp only [L₀, buildOrderedChannelIneqs, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_finRange, true_and]
      right; right; exact ⟨k, rfl⟩
    have hLoMap : (-B, fun i : Fin ((k.val + 1) + (m - (k.val + 1))) =>
        if i.val = (Fin.last k.val).val then (-1 : ℝ) else 0) ∈ L₀.map (castIneq hm) := by
      refine List.mem_map.mpr ⟨(-B, fun i : Fin m => if i.val = k.val then (-1 : ℝ) else 0), hLo0, ?_⟩
      ext <;> simp [castIneq]
    have hHiMap : (-B, fun i : Fin ((k.val + 1) + (m - (k.val + 1))) =>
        if i.val = (Fin.last k.val).val then (1 : ℝ) else 0) ∈ L₀.map (castIneq hm) := by
      refine List.mem_map.mpr ⟨(-B, fun i : Fin m => if i.val = k.val then (1 : ℝ) else 0), hHi0, ?_⟩
      ext <;> simp [castIneq]
    have hLoK := fmElimSteps_preserves_box (k.val + 1) (m - (k.val + 1))
      (L₀.map (castIneq hm)) (-B) (Fin.last k.val) (-1) hLoMap
    have hHiK := fmElimSteps_preserves_box (k.val + 1) (m - (k.val + 1))
      (L₀.map (castIneq hm)) (-B) (Fin.last k.val) 1 hHiMap
    constructor
    · intro hempty
      have hmem : fmLowerOf (-B, fun i : Fin (k.val + 1) =>
          if i.val = (Fin.last k.val).val then (-1 : ℝ) else 0) ∈ fmLowers (Lk k) :=
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hLoK, by simp⟩, rfl⟩
      dsimp only at hempty; change fmLowers (Lk k) = [] at hempty; rw [hempty] at hmem; cases hmem
    · intro hempty
      have hmem : fmUpperOf (-B, fun i : Fin (k.val + 1) =>
          if i.val = (Fin.last k.val).val then (1 : ℝ) else 0) ∈ fmUppers (Lk k) :=
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hHiK, by simp⟩, rfl⟩
      change fmUppers (Lk k) = [] at hempty
      rw [hempty] at hmem; cases hmem
  · intro k earlier hex z
    have hiff := buildOrderedChannelIneqs_iff d hd w hw1 hwsum
    have hZ : fmSat (fmZeros (Lk k)) earlier := by
      rcases hex with ⟨x₀, hx₀, hearl₀⟩
      have hsat : fmSat (Lk k) (Fin.snoc earlier (x₀ k)) :=
        (fm_exists_prefix_snoc L₀ k (by omega) earlier (x₀ k)).mp ⟨x₀, (hiff x₀).mpr hx₀, hearl₀, rfl⟩
      exact ((fmSat_snoc_iff (Lk k) earlier (x₀ k)).mp hsat).1
    have hmain : (∃ x : Fin m → ℝ,
        ((-1 : ℝ) / ((d : ℝ) - 1) ≤ ∑ i, w i * x i ∧
          (∀ i : Fin m, ∑ j, w j * x j ≤ 1 + (d : ℝ) * x i) ∧ Monotone x) ∧
        (∀ j : Fin k.val, x ⟨j.val, lt_trans j.isLt k.isLt⟩ = earlier j) ∧ x k = z) ↔
        fmSat (Lk k) (Fin.snoc earlier z) := by
      rw [← fm_exists_prefix_snoc L₀ k (by omega) earlier z]
      constructor
      · rintro ⟨x, hx, he, hxk⟩; exact ⟨x, (hiff x).mpr hx, he, hxk⟩
      · rintro ⟨x, hx, he, hxk⟩; exact ⟨x, (hiff x).mp hx, he, hxk⟩
    dsimp only
    change (∃ x : Fin m → ℝ, ((-1 : ℝ) / ((d : ℝ) - 1) ≤ ∑ i, w i * x i ∧ (∀ i : Fin m, ∑ j, w j * x j ≤ 1 + (d : ℝ) * x i) ∧ Monotone x) ∧ (∀ j : Fin k.val, x ⟨j.val, lt_trans j.isLt k.isLt⟩ = earlier j) ∧ x k = z) ↔ _
    rw [hmain, fmSat_snoc_iff]
    exact ⟨fun ⟨_, hL, hU⟩ => ⟨hL, hU⟩, fun ⟨hL, hU⟩ => ⟨hZ, hL, hU⟩⟩

