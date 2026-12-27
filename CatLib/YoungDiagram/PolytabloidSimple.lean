/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.YoungDiagram.Polytabloid
public import Mathlib.Tactic.Group
public import CatLib.RepresentationTheory.SpechtProjector

@[expose] public section
/-!
# Polytabloids over the rationals

The native Young projector acts on the tabloid permutation module.
Its orbit map identifies the left ideal of the projector with the
span of the polytabloids. Simplicity thus follows from the existing
Young symmetrizer construction.
-/

open CatLib.Specht
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open MonoidAlgebra Equiv
open scoped MonoidAlgebra

namespace YoungDiagram

section FibreSum

variable {N : ℕ}

/-- The sum of the permutations that keep a function on the points, weighted by a character. -/
noncomputable def fibreSum (χ : Perm (Fin N) →* ℚ) (g : Fin N → ℕ) : ℚ[Perm (Fin N)] :=
  ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin N) => ∀ a, g (π a) = g a), χ π • of ℚ _ π

/-- The sign of a permutation as a rational number. -/
noncomputable def signRat (N : ℕ) : Perm (Fin N) →* ℚ :=
  (Int.castRingHom ℚ).toMonoidHom.comp ((Units.coeHom ℤ).comp Perm.sign)

/-- A permutation that keeps the function is absorbed from the right by its weight. -/
theorem fibreSum_mul_of (χ : Perm (Fin N) →* ℚ) {g : Fin N → ℕ} {s : Perm (Fin N)}
    (hs : ∀ a, g (s a) = g a) : fibreSum χ g * of ℚ _ s = χ s⁻¹ • fibreSum χ g := by
  simp only [fibreSum, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, ← map_mul, smul_smul]
  refine Finset.sum_nbij' (fun π => π * s) (fun π => π * s⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro a
    rw [Perm.mul_apply, hπ, hs]
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    intro a
    rw [Perm.mul_apply, hπ, ← hs (s⁻¹ a), Perm.coe_inv, Equiv.apply_symm_apply]
  · intro π _; simp
  · intro π _; simp
  · intro π _
    rw [map_mul χ, mul_comm (χ s⁻¹), ← map_mul χ, mul_inv_cancel_right]

/-- Conjugating the weighted sum by a permutation moves the function along it. -/
theorem of_mul_fibreSum_eq (χ : Perm (Fin N) →* ℚ) (g : Fin N → ℕ) (s : Perm (Fin N)) :
    of ℚ _ s * fibreSum χ g = fibreSum χ (g ∘ s.symm) * of ℚ _ s := by
  simp only [fibreSum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul]
  refine Finset.sum_nbij' (fun π => s * π * s⁻¹) (fun π => s⁻¹ * π * s) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact fun a => by simpa using hπ (s⁻¹ a)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact fun a => by simpa using hπ (s a)
  · intro π _; group
  · intro π _; group
  · intro π _
    rw [map_mul χ, map_mul χ, mul_comm (χ s) (χ π), mul_assoc, ← map_mul χ, mul_inv_cancel,
      map_one, mul_one, inv_mul_cancel_right]

end FibreSum

variable (μ : YoungDiagram)

/-- The column of an entry in a numbering. -/
def entryCol (t : μ.cells ≃ Fin μ.cells.card) : Fin μ.cells.card → ℕ := fun a => (t.symm a).1.2

/-- A place permutation moves a tabloid along its inverse. -/
theorem placePermutationFun_single {N : ℕ} (σ : Perm (Fin N)) (f : Fin N → ℕ) (c : ℚ) :
    Representation.placePermutationFun ℚ N ℕ σ (single f c) = single (f ∘ σ.symm) c := by
  let _ := arrowAction (G := Perm (Fin N)) (A := Fin N) (B := ℕ)
  exact Representation.ofMulAction_single σ f c

/-- The coefficient of a permuted vector. -/
theorem coeff_placePermutationFun {N : ℕ} (σ : Perm (Fin N)) (y : ℚ[Fin N → ℕ])
    (f : Fin N → ℕ) :
    (Representation.placePermutationFun ℚ N ℕ σ y).coeff f = y.coeff (f ∘ σ) := by
  classical
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | single g c =>
    have hiff : g ∘ σ.symm = f ↔ g = f ∘ σ := by
      constructor
      · rintro rfl; funext a; simp
      · rintro rfl; funext a; simp
    rw [placePermutationFun_single]
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, hiff]

/-- The coefficient of a weighted sum applied to a vector. -/
theorem coeff_fibreSum_apply {N : ℕ} (χ : Perm (Fin N) →* ℚ) (g : Fin N → ℕ) (y : ℚ[Fin N → ℕ])
    (f : Fin N → ℕ) :
    ((Representation.placePermutationFun ℚ N ℕ).asAlgebraHom (fibreSum χ g) y).coeff f =
      ∑ π ∈ Finset.univ.filter (fun π : Perm (Fin N) => ∀ a, g (π a) = g a),
        χ π * y.coeff (f ∘ π) := by
  rw [fibreSum, map_sum, LinearMap.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_smul, Representation.asAlgebraHom_of, LinearMap.smul_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, coeff_placePermutationFun, smul_eq_mul]

/-- A polytabloid is the signed column sum applied to its tabloid. -/
theorem polytabloid_eq (t : μ.cells ≃ Fin μ.cells.card) :
    μ.polytabloid ℚ t = (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
      (fibreSum (signRat _) (μ.entryCol t)) (single (μ.tabloid t) 1) := by
  simp only [polytabloid, fibreSum, map_sum, LinearMap.sum_apply, map_smul,
    Representation.asAlgebraHom_of, LinearMap.smul_apply, placePermutationFun_single]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℚ]
  rfl

/-- The coefficient of a polytabloid at its own tabloid is one. -/
theorem coeff_polytabloid_self (t : μ.cells ≃ Fin μ.cells.card) :
    (μ.polytabloid ℚ t).coeff (μ.tabloid t) = 1 := by
  classical
  rw [polytabloid_eq, coeff_fibreSum_apply, Finset.sum_eq_single 1]
  · simp
  · intro π hπ hne
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right, mul_zero]
    intro h
    refine hne (Equiv.ext fun a => t.symm.injective (Subtype.ext (Prod.ext ?_ ?_)))
    · exact (congrFun h a).symm
    · exact (Finset.mem_filter.1 hπ).2 a
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩) h

/-- Moving a polytabloid by a permutation gives the polytabloid of the moved numbering. -/
theorem placePermutationFun_polytabloid_eq_trans (t : μ.cells ≃ Fin μ.cells.card)
    (σ : Perm (Fin μ.cells.card)) :
    Representation.placePermutationFun ℚ μ.cells.card ℕ σ (μ.polytabloid ℚ t) =
      μ.polytabloid ℚ (t.trans σ) := by
  rw [polytabloid_eq, polytabloid_eq, ← Representation.asAlgebraHom_of, ← Module.End.mul_apply,
    ← map_mul, of_mul_fibreSum_eq, map_mul, Module.End.mul_apply, Representation.asAlgebraHom_of,
    placePermutationFun_single]
  rfl

/-- A numbering in the orientation used by the Young symmetrizer construction. -/
noncomputable def asTableau (t : μ.cells ≃ Fin μ.cells.card) :
    Tableau (μ.toPartition (n := μ.cells.card) rfl) :=
  t.symm.trans (Equiv.subtypeEquiv (Equiv.refl (ℕ × ℕ)) (by intro x; rw [ofPartition_toPartition]; rfl))

theorem asTableau_row (t : μ.cells ≃ Fin μ.cells.card) (i) :
    (μ.asTableau t).row i = μ.tabloid t i := rfl

theorem asTableau_col (t : μ.cells ≃ Fin μ.cells.card) (i) :
    (μ.asTableau t).col i = μ.entryCol t i := rfl

/-- The signed column sum of a numbering sends every tabloid of the diagram to a multiple of its
polytabloid. -/
theorem fibreSum_single_mem_line (s t : μ.cells ≃ Fin μ.cells.card) :
    (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
        (fibreSum (signRat _) (μ.entryCol t)) (single (μ.tabloid s) 1) ∈
      ℚ ∙ μ.polytabloid ℚ t := by
  classical
  by_cases hrep : ∃ a b, a ≠ b ∧ μ.entryCol t a = μ.entryCol t b ∧
      μ.tabloid s a = μ.tabloid s b
  · -- a transposition in the column fixes the tabloid
    obtain ⟨a, b, hab, hc, hf⟩ := hrep
    have hswap : ∀ {g : Fin μ.cells.card → ℕ}, g a = g b → ∀ x, g (swap a b x) = g x := by
      intro g hg x
      rcases eq_or_ne x a with rfl | hxa
      · rw [swap_apply_left, hg]
      · rcases eq_or_ne x b with rfl | hxb
        · rw [swap_apply_right, hg]
        · rw [swap_apply_of_ne_of_ne hxa hxb]
    set x := (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
      (fibreSum (signRat _) (μ.entryCol t)) (single (μ.tabloid s) 1) with hx
    have h1 : (Representation.placePermutationFun ℚ μ.cells.card ℕ).asAlgebraHom
        (fibreSum (signRat _) (μ.entryCol t) * of ℚ _ (swap a b)) (single (μ.tabloid s) 1) = x := by
      rw [map_mul, Module.End.mul_apply, Representation.asAlgebraHom_of,
        placePermutationFun_single, symm_swap,
        show μ.tabloid s ∘ swap a b = μ.tabloid s from funext (hswap hf), hx]
    rw [fibreSum_mul_of _ (hswap hc), map_smul, LinearMap.smul_apply, ← hx] at h1
    have hsign : signRat _ (swap a b)⁻¹ = -1 := by simp [signRat, Perm.sign_swap hab]
    rw [hsign] at h1
    have h2 : (2 : ℚ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      rw [neg_one_smul, neg_add_cancel]
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero]
    exact zero_mem _
  · push Not at hrep
    let T := μ.asTableau t
    let g := s.symm.trans t
    have hr (i) : T.row (g i) = μ.tabloid s i := by
      rw [asTableau_row, tabloid]
      simp [g, tabloid]
    have hi : Function.Injective (T.intermediate T g) := by
      intro a b he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      rw [hr, hr] at h₁
      by_contra hne
      exact hrep a b hne h₂ h₁
    obtain ⟨c, hc⟩ := T.permutation T g hi le_rfl
    let π := c⁻¹
    have hkeep : ∀ a, μ.entryCol t (π a) = μ.entryCol t a := fun a => by
      simpa [π, asTableau_col, T] using (hc (c⁻¹ a)).2.symm
    have hf : μ.tabloid s = μ.tabloid t ∘ π.symm :=
      funext fun a => ((hc a).1.trans (hr a)).symm
    rw [hf, ← placePermutationFun_single, ← Representation.asAlgebraHom_of,
      ← Module.End.mul_apply, ← map_mul, fibreSum_mul_of _ hkeep, map_smul, LinearMap.smul_apply,
      ← polytabloid_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

local notation "N" => μ.cells.card
local notation "A" => ℚ[Perm (Fin N)]
local notation "ψ" => Representation.asAlgebraHom (Representation.placePermutationFun ℚ N ℕ)
local notation "p" => μ.toPartition (n := N) rfl

/-- The Young column sum is the alternating operator of this numbering. -/
theorem fibreSum_eq_columnSum (t : μ.cells ≃ Fin N) :
    (μ.asTableau t).columnSum ℚ = fibreSum (signRat N) (μ.entryCol t) := by
  classical
  unfold Tableau.columnSum fibreSum
  refine Finset.sum_bij (fun c _ => c.val) (fun c _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property⟩)
    (fun a _ b _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  exact fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩

/-- The orbit of a tabloid under the Young symmetrizer starts at its polytabloid. -/
theorem young_tabloid (t : μ.cells ≃ Fin N) :
    ψ ((μ.asTableau t).young ℚ) (single (μ.tabloid t) 1) =
      (Nat.card (μ.asTableau t).rows : ℚ) • μ.polytabloid ℚ t := by
  classical
  rw [Tableau.young, map_mul, Module.End.mul_apply, fibreSum_eq_columnSum, polytabloid_eq,
    ← map_smul]
  congr 1
  rw [Tableau.rowSum, map_sum, LinearMap.sum_apply, Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Representation.asAlgebraHom_of, placePermutationFun_single]
  exact congrArg (fun f => single f (1 : ℚ)) (funext fun i =>
    (μ.asTableau t).rows.inv_mem r.property i)

/-- The polytabloids are generated by one tabloid under the Young projector ideal. -/
theorem exists_projector_map :
    ∃ F : space ℚ p →ₗ[ℚ] ℚ[Fin N → ℕ],
      (∀ a : A, ∀ z, F (a • z) = ψ a (F z)) ∧
      LinearMap.range F = (μ.spechtSubrep ℚ).toSubmodule := by
  classical
  let t : μ.cells ≃ Fin N := ((tableau p).trans (Equiv.subtypeEquiv
    (Equiv.refl (ℕ × ℕ)) (by intro x; rw [ofPartition_toPartition]; rfl))).symm
  have ht : μ.asTableau t = tableau p := Equiv.ext fun i => Subtype.ext rfl
  let b : ℚ[Fin N → ℕ] := single (μ.tabloid t) 1
  let F : space ℚ p →ₗ[ℚ] ℚ[Fin N → ℕ] :=
    { toFun z := ψ z.val b
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  have hmul (a : A) (z : space ℚ p) : F (a • z) = ψ a (F z) := by
    change ψ (a * z.val) b = _
    rw [map_mul, Module.End.mul_apply]
    rfl
  refine ⟨F, hmul, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp x.property
    change ψ x.val b ∈ _
    rw [← ha, projector, map_mul, Module.End.mul_apply, map_smul, LinearMap.smul_apply]
    have eq := μ.young_tabloid t
    rw [ht] at eq
    unfold b
    rw [eq]
    have hm : μ.polytabloid ℚ t ∈ (μ.spechtSubrep ℚ).toSubmodule := Submodule.subset_span ⟨t,rfl⟩
    exact (μ.spechtSubrep ℚ).asSubmodule.smul_mem a
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hm))
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    have hm : (tableau p).young ℚ ∈ space ℚ p := by
      refine Ideal.mem_span_singleton'.mpr ⟨(tableau p).young ℚ,?_⟩
      rw [projector, mul_smul_comm]
      exact ((tableau p).normalize ℚ).choose_spec
    have hn : (Nat.card (μ.asTableau t).rows : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    refine (Submodule.smul_mem_iff _ hn).mp ⟨of ℚ _ (t.symm.trans s) • ⟨_,hm⟩, ?_⟩
    rw [hmul, Representation.asAlgebraHom_of]
    change Representation.placePermutationFun ℚ N ℕ _ (ψ ((tableau p).young ℚ)
      (single (μ.tabloid t) 1)) = _
    rw [← ht, young_tabloid, map_smul, placePermutationFun_polytabloid_eq_trans,
      ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

/-- **The span of the polytabloids over `ℚ` is irreducible.** -/
theorem spechtSubrep_eq_bot_or_eq_top (U : Submodule ℚ ℚ[Fin μ.cells.card → ℕ])
    (hle : U ≤ (μ.spechtSubrep ℚ).toSubmodule)
    (hU : ∀ σ, ∀ u ∈ U, Representation.placePermutationFun ℚ μ.cells.card ℕ σ u ∈ U) :
    U = ⊥ ∨ U = (μ.spechtSubrep ℚ).toSubmodule := by
  classical
  refine or_iff_not_imp_left.2 fun hne => le_antisymm hle ?_
  obtain ⟨u, huU, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let W : Subrepresentation (Representation.placePermutationFun ℚ N ℕ) :=
    ⟨U, fun g _ h => hU g _ h⟩
  obtain ⟨F, hF, hr⟩ := μ.exists_projector_map
  obtain ⟨x,hx⟩ := (hr.symm ▸ hle huU : u ∈ LinearMap.range F)
  have hx0 : x ≠ 0 := fun e => hu (by rw [← hx,e,map_zero])
  intro z hz
  obtain ⟨y,rfl⟩ := (hr.symm ▸ hz : z ∈ LinearMap.range F)
  obtain ⟨a,ha⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp
    (simple_space ℚ p)).2 _ hx0 y
  change a • x = y at ha
  rw [← ha,hF,hx]
  exact W.asSubmodule.smul_mem a huU

/-- Identification of the native Young projector module and the classical
polytabloid module, respecting the full group algebra action. -/
theorem exists_projectorEquiv :
    ∃ e : space ℚ p ≃ₗ[ℚ] (μ.spechtSubrep ℚ).toSubmodule,
      ∀ a : A, ∀ z, (e (a • z)).val = ψ a (e z) := by
  obtain ⟨F, hF, hr⟩ := μ.exists_projector_map
  let f := F.codRestrict (μ.spechtSubrep ℚ).toSubmodule (fun x =>
    hr ▸ (LinearMap.mem_range_self F x))
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have h0 : F x = 0 := congrArg Subtype.val (show f x = 0 from hx)
    by_contra hx0
    let t : μ.cells ≃ Fin N := Fintype.equivFinOfCardEq (by simp)
    have hm : μ.polytabloid ℚ t ∈ (μ.spechtSubrep ℚ).toSubmodule := Submodule.subset_span ⟨t,rfl⟩
    obtain ⟨y,hy⟩ := (hr.symm ▸ hm : μ.polytabloid ℚ t ∈ LinearMap.range F)
    obtain ⟨a,ha⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp
      (simple_space ℚ p)).2 _ hx0 y
    change a • x = y at ha
    have h := μ.coeff_polytabloid_self t
    rw [← hy, ← ha, hF, h0, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    exact zero_ne_one h
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := (hr.symm ▸ z.property : z.val ∈ LinearMap.range F)
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hs⟩, hF⟩

end YoungDiagram
