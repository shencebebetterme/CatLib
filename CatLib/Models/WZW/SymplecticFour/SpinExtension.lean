/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:49:44 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.SpinOperator
public import CatLib.Models.WZW.SymplecticFour.Anisotropy
public import CatLib.TensorCategory.Sphericalization.SphericalDescent

/-! # Adjoining the boson to the spin quotient
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour.Spin

open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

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

theorem construct :
    ∃ (_ : MonObj adjointCarrier), IsConnectedEtaleAlgebraObject ℂ adjointCarrier := by
  obtain ⟨Q, m, hq, h⟩ := spin_quotient
  obtain ⟨A, n, i, j, mi, mj, ha⟩ := join_etale hq
  obtain ⟨e⟩ := extension_iso_of_proper ha i (proper_join hq ha i j h)
  let := MonObj.ofIso e
  exact ⟨_, ha.of_iso e⟩

end CatLib.WZW.SymplecticFour.Spin

namespace CatLib.WZW.SymplecticFour
open CategoryTheory Witt
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- The algebra on the vacuum branching object of the adjoint embedding,
obtained by adjoining the order-two boson to the spin quotient. -/
@[instance_reducible] def adjointAlgebra : MonObj adjointCarrier := Spin.construct.choose

attribute [local instance] adjointAlgebra

/-- This choice of multiplication is connected, commutative and separable. -/
theorem adjointAlgebra_etale : IsConnectedEtaleAlgebraObject ℂ adjointCarrier :=
  Spin.construct.choose_spec

/-- The adjoint Witt identity for the level-four quantum group category. -/
theorem class_eq_ising {σ : ℂ ≃+* ℂ} (hs : σ Ising.ζ = Ising.ζ ^ 3) :
    classOf ambient = classOf (Ising.model21 σ) :=
  class_eq_ising_of_etale hs adjointAlgebra_etale

end CatLib.WZW.SymplecticFour
