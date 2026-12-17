/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:32:50 +08:00
-/
module

public import CatLib.Models.WZW.SpecialLinearFour.SimpleCurrent
public import CatLib.Models.WZW.SpecialLinearFour.IsingCharge
public import CatLib.Models.WZW.SpecialLinearFour.Operator
public import CatLib.FusionCategory.InvertibleSummand
public import CatLib.FusionCategory.Witt.ChargeRank
public import CatLib.FusionCategory.Witt.Extension
public import CatLib.TensorCategory.Sphericalization.SphericalDescent

/-! # Construction of the adjoint algebra in W(sl₄,4)

Adjoin the order-two boson to the Clifford quotient. The exterior
channel forces a proper extension, and the charge bounds its size.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SpecialLinearFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
open Witt
attribute [local instance] regular

theorem etale_support (A : S) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (i : Label) (h : Module.finrank ℂ ((labels i).rep ⟶ A) ≠ 0) :
    i = empty ∨ i = boson ∨ i = adjointWeight ∨ i = adjointComplement := by
  have s := twistScalar_eq_one_of_occurs ℂ R A (S_positive.twist_eq_id ha) (labels i) h
  exact (twist_eq_one_iff i).mp (((quantumModel typeA 4).twistScalar_eq i).symm.trans s)

variable {A : S} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (u : T ⟶ A) [IsMonHom u]

def mult (A : S) (i : Label) := Module.finrank ℂ ((labels i).rep ⟶ A)

include ha in
private theorem mult_vacuum : mult A empty = 1 := by
  change Module.finrank ℂ ((labels empty).rep ⟶ A) = 1
  rw [labels_empty]
  exact (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl A)).finrank_eq.trans ha.2

include ha in
private theorem supported (i : Label) (h : mult A i ≠ 0) :
    i = empty ∨ i = boson ∨ i = adjointWeight ∨ i = adjointComplement :=
  etale_support A ha i h

include ha u in
private theorem mult_flip (i : Label) : mult A i = mult A (flip i) := by
  let := regular_etale.splitMono u ha.not_isZero
  let j := (biprod.inr : J.rep ⟶ T) ≫ u
  have nz : j ≠ 0 := by
    intro z
    have eq : (biprod.inr : J.rep ⟶ T) = 0 := (cancel_mono u).mp (z.trans (zero_comp ..).symm)
    exact id_nonzero J.rep (by
      rw [← biprod.inr_snd (X := 𝟙_ S), eq, zero_comp])
  exact ha.finrank_invertible_summand J_invertible nz (J_tensor i).some

include ha u in
private theorem fpDim_extension :
    fusionFPDim ℂ A = 2 + 2 * (mult A adjointWeight : ℝ) * dim adjointWeight := by
  let := SimpleClass.fintype ℂ S
  let t : Finset Label := {empty, boson, adjointWeight, adjointComplement}
  have v := mult_vacuum ha
  have w := (mult_flip ha u empty).symm.trans v
  rw [flip_empty] at w
  have b : mult A adjointComplement = mult A adjointWeight :=
    (mult_flip ha u adjointWeight).symm
  have c : dim adjointComplement = dim adjointWeight := by
    rw [dim_eq,dim_eq adjointWeight,show coeff adjointComplement = coeff adjointWeight by decide]
  have d : dim boson = 1 := J_fpDim
  rw [fusionFPDim_sum_simples, ← Equiv.sum_comp labels]
  change (∑ i : Label, (mult A i : ℝ) * dim i) = _
  rw [← Finset.sum_subset (Finset.subset_univ t) (by
    intro i _ hi
    have hz : mult A i = 0 := by
      by_contra hn
      exact hi (by simpa [t] using supported ha i hn)
    simp [hz])]
  unfold t
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, v, w, b, c, d, dim_empty, Nat.cast_one]
  ring


private theorem large : 2 < dim adjointWeight := by
  rw [dim_eq,show coeff adjointWeight = (3,2,0,0) by decide]
  simp [val]
  linarith [y_pos]

private theorem only_one {x d : ℝ} {n : ℕ} (hd : 2 < d)
    (e : x = 2 + 2 * n * d) (low : 4 ≤ x) (high : 2 * x ^ 2 ≤ (4 + 4 * d) ^ 2) :
    n = 1 := by
  have pos : n ≠ 0 := by
    intro z
    rw [z, Nat.cast_zero, mul_zero, zero_mul, add_zero] at e
    linarith
  by_contra ne
  have hn : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have b : 2 + 4 * d ≤ x := by nlinarith
  have c : (2 + 4 * d) ^ 2 ≤ x ^ 2 := by gcongr
  nlinarith

include ha u in
/-- Every connected étale extension of `T` of dimension at least four
has exactly the four prescribed summands, each with multiplicity one. -/
theorem extension_data (low : 4 ≤ fusionFPDim ℂ A) :
    ∀ i : Label, mult A i = if i = empty ∨ i = boson ∨ i = adjointWeight ∨ i = adjointComplement then 1 else 0 := by
  let := SimpleClass.fintype ℂ S
  have charge : multiplicativeCentralCharge (RibbonCategory.ribbon (C := S)) ≠ 1 :=
    S_charge.trans_ne (Ising.ζ_primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have high : 2 * fusionFPDim ℂ A ^ 2 ≤ fusionGlobalFPDim (C := S) ℂ :=
    two_le_local_globalFPDim_of_charge_ne_one (X := Witt.ofCategory ℂ S (quantumModel typeA 4).nondegenerate) S_positive charge A ha
  rw [S_globalFPDim] at high
  have one := only_one large (fpDim_extension ha u) low high
  intro i
  split
  · rename_i h
    rcases h with rfl | rfl | rfl | rfl
    · exact mult_vacuum ha
    · rw [← flip_empty, ← mult_flip ha u, mult_vacuum ha]
    · exact one
    · exact (mult_flip ha u adjointWeight).symm.trans one
  · rename_i h
    by_contra ne
    exact h (supported ha i ne)

include ha u in
/-- A proper connected étale extension of the order-two regular algebra
has the adjoint branching object. The new summands occur in a pair. -/
theorem extension_of_proper (h : ¬ IsIso u) : ∀ i : Label, mult A i = if i = empty ∨ i = boson ∨ i = adjointWeight ∨ i = adjointComplement then 1 else 0 := by
  have e := fpDim_extension ha u
  have pos : mult A adjointWeight ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero, mul_zero, zero_mul, add_zero] at e
    exact h (regular_etale.isIso_of_fpDim ha u ((regular_fpDim (Iso.refl T)).trans e.symm))
  have n : 1 ≤ (mult A adjointWeight : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr pos
  exact extension_data ha u (by nlinarith [large])


namespace Spin

open MonoidalLinear MonoidalPreadditive BraidedCategory
open Category Preadditive

attribute [local instance] Abelian.hasFiniteBiproducts regular
open MonObj

/-- The tensor product of two commutative algebras that centralize
one another is commutative. Only the mixed crossings need cancel. -/
theorem comm_tensor {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (M N : D) [MonObj M] [MonObj N] [IsCommMonObj M] [IsCommMonObj N]
    (h : (β_ N M).hom = (β_ M N).inv) : IsCommMonObj (M ⊗ N) where
  mul_comm := by
    simp [← IsIso.inv_comp_eq, tensorμ, ← associator_inv_naturality_left_assoc,
      ← associator_naturality_right_assoc, h, ← tensorHom_def_assoc, -whiskerRight_tensor,
      -tensor_whiskerLeft, MonObj.tensorObj.mul_def, ← MonoidalCategory.whiskerLeft_comp_assoc,
      -MonoidalCategory.whiskerLeft_comp]

theorem j_central (a : Label) (h : a.twist = 1) : (doubleBraiding J.rep (X a)).hom = 𝟙 _ := by
  have hf : (flip a).twist = 1 := by
    rw [twist_eq_one_iff] at h ⊢
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have t : R.θ.hom.app (J.rep ⊗ X a) = 𝟙 _ := by
    let e := (J_tensor a).some
    apply (cancel_epi e.inv).mp
    have m := R.θ.hom.naturality e.inv
    change e.inv ≫ R.θ.hom.app (J.rep ⊗ X a) = R.θ.hom.app (X (flip a)) ≫ e.inv at m
    rw [m, θ, hf, one_smul]
    simp [X,e]
  rw [R.tensor,J_twist,θ a,h,one_smul] at t
  simpa using t

theorem central {Q : S} [MonObj Q] (hq : IsConnectedEtaleAlgebraObject ℂ Q) :
    (β_ Q T).hom = (β_ T Q).inv := by
  have cj : (β_ J.rep Q).hom ≫ (β_ Q J.rep).hom = 𝟙 _ := by
    apply hom_ext_from_mapped_simples ℂ (tensorLeft J.rep) (X := Q)
    intro l f
    obtain ⟨a,rfl⟩ := labels.surjective l
    by_cases n : f = 0
    · simp [n]
    have h : a.twist = 1 := by
      rw [twist_eq_one_iff]
      have t := etale_support Q hq a
        (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,n⟩).ne'
      tauto
    have e : (β_ J.rep (X a)).hom ≫ (β_ (X a) J.rep).hom = 𝟙 _ := j_central a h
    change J.rep ◁ f ≫ _ = J.rep ◁ f ≫ _
    rw [braiding_naturality_right_assoc, braiding_naturality_left, ← assoc, e, id_comp,comp_id]
  apply Iso.inv_ext'
  have both : (biprod.fst : T ⟶ 𝟙_ S) ≫ biprod.inl +
      (biprod.snd : T ⟶ J.rep) ≫ biprod.inr = 𝟙 _ := biprod.total
  have ex (g : T ⊗ Q ⟶ T ⊗ Q) :
      g = (biprod.fst : T ⟶ 𝟙_ S) ▷ Q ≫ (biprod.inl : 𝟙_ S ⟶ T) ▷ Q ≫ g +
        (biprod.snd : T ⟶ J.rep) ▷ Q ≫ (biprod.inr : J.rep ⟶ T) ▷ Q ≫ g := by
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← add_comp, ← add_whiskerRight,
      both, id_whiskerRight, id_comp]
  rw [ex (_ ≫ _), braiding_naturality_left_assoc, braiding_naturality_right,
    braiding_naturality_left_assoc (biprod.inr : J.rep ⟶ T), braiding_naturality_right, ← assoc (β_ J.rep Q).hom, cj]
  simp only [braiding_tensorUnit_left, braiding_tensorUnit_right, assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, id_comp, ← comp_whiskerRight, ← add_whiskerRight, both, id_whiskerRight]

theorem join_etale {Q : S} [MonObj Q] (hq : IsConnectedEtaleAlgebraObject ℂ Q) :
    ∃ (B : S) (_ : MonObj B) (i : T ⟶ B) (j : Q ⟶ B), IsMonHom i ∧ IsMonHom j ∧
      IsConnectedEtaleAlgebraObject ℂ B := by
  let := regular_etale.1.1
  let := hq.1.1
  let := comm_tensor T Q (central hq)
  have nz : 𝟙 (T ⊗ Q) ≠ 0 := by
    intro e
    apply hq.not_isZero
    apply IsZero.of_epi_eq_zero (λ_ Q).hom
    have g : 𝟙 ((𝟙_ S) ⊗ Q) = 0 := by
      rw [← id_whiskerRight, ← biprod.inl_fst (X := 𝟙_ S) (Y := J.rep),
        comp_whiskerRight, ← comp_id ((biprod.inl : 𝟙_ S ⟶ T) ▷ Q),e,comp_zero,zero_comp]
    rw [← id_comp (λ_ Q).hom,g,zero_comp]
  obtain ⟨A,v,_,mv,ha⟩ := Frobenius.exists_etale_quotient ℂ (T ⊗ Q) nz
  let iq : Mon.trivial S ⟶ Mon.mk Q := default
  let it : Mon.trivial S ⟶ Mon.mk T := default
  let : IsMonHom η[Q] := iq.isMonHom_hom
  let : IsMonHom η[T] := it.isMonHom_hom
  exact ⟨A.X,_, (ρ_ T).inv ≫ T ◁ η[Q] ≫ v, (λ_ Q).inv ≫ η[T] ▷ Q ≫ v,
    inferInstance,inferInstance,ha⟩

/-- Tensoring the vector square with the boson contributes no exterior channel. -/
theorem boson_absent (f : X wedge ⟶ (V ⊗ V) ⊗ J.rep) : f = 0 := by
  let e : (V ⊗ V) ⊗ J.rep ≅ V ⊗ X (flip vector) :=
    (α_ V V J.rep) ≪≫ whiskerLeftIso V ((β_ V J.rep) ≪≫ (J_tensor vector).some)
  apply (cancel_mono e.hom).mp
  rw [zero_comp]
  exact path_zero (show ¬Adj (flip vector) wedge by decide) _

theorem regular_bound : Module.finrank ℂ (X wedge ⟶ (V ⊗ V) ⊗ T) ≤ 1 := by
  let U := V ⊗ V
  let g : U ⊗ T ⟶ U := U ◁ biprod.fst ≫ (ρ_ U).hom
  let l : U ⟶ U ⊗ T := (ρ_ U).inv ≫ U ◁ biprod.inl
  have recov (f : X wedge ⟶ U ⊗ T) : (f ≫ g) ≫ l = f := by
    have total : U ◁ ((biprod.fst : T ⟶ 𝟙_ S) ≫ biprod.inl +
        (biprod.snd : T ⟶ J.rep) ≫ biprod.inr) = 𝟙 _ := by rw [biprod.total,whiskerLeft_id]
    have m := congrArg (f ≫ ·) total
    rw [whiskerLeft_add, whiskerLeft_comp, whiskerLeft_comp, comp_add, comp_id,
      ← assoc f (U ◁ biprod.snd), boson_absent (f ≫ U ◁ biprod.snd), zero_comp, add_zero] at m
    simpa only [g,l,assoc,Iso.hom_inv_id_assoc] using m
  have h : Function.Injective (Linear.rightComp ℂ (X wedge) g) := by
    intro f k he
    change f ≫ g = k ≫ g at he
    exact (recov f).symm.trans ((congrArg (· ≫ l) he).trans (recov k))
  exact (LinearMap.finrank_le_finrank_of_injective h).trans
    ((vector_fusion vector wedge).trans (ite_eq_left (by decide))).le

theorem proper_join {Q A : S} [MonObj Q] [MonObj A]
    (hq : IsConnectedEtaleAlgebraObject ℂ Q) (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (i : T ⟶ A) (j : Q ⟶ A) [IsMonHom j]
    (h : 1 < Module.finrank ℂ (X wedge ⟶ (V ⊗ V) ⊗ Q)) : ¬ IsIso i := by
  intro hi
  let := hq.splitMono j ha.not_isZero
  let g := (V ⊗ V) ◁ (j ≫ inv i)
  let l := (V ⊗ V) ◁ (i ≫ retraction j)
  have e : g ≫ l = 𝟙 _ := by
    unfold g l
    rw [← whiskerLeft_comp]
    simp
  have inj : Function.Injective (Linear.rightComp ℂ (X wedge) g) := by
    intro f k hfk
    change f ≫ g = k ≫ g at hfk
    simpa only [assoc, e, comp_id] using congrArg (· ≫ l) hfk
  exact h.not_ge ((LinearMap.finrank_le_finrank_of_injective inj).trans regular_bound)



end Spin

/-- The adjoint embedding vacuum, including the multiplicity of every simple. -/
theorem exists_adjoint :
    ∃ (A : S) (_ : MonObj A), IsConnectedEtaleAlgebraObject ℂ A ∧
    ∀ a : Label, Module.finrank ℂ ((labels a).rep ⟶ A) =
      if a = empty ∨ a = boson ∨ a = adjointWeight ∨ a = adjointComplement then 1 else 0 := by
  obtain ⟨Q, m, hq, h⟩ := Spin.spin_quotient
  obtain ⟨A, n, i, j, mi, mj, ha⟩ := Spin.join_etale hq
  exact ⟨A, n, ha, extension_of_proper ha i (Spin.proper_join hq ha i j h)⟩

end CatLib.WZW.SpecialLinearFour
