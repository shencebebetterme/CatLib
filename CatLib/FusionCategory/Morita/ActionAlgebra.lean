/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:19:45 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CentralSubquotients
public import CatLib.TensorCategory.Module.ModuleBaseChange
public import CatLib.TensorCategory.Module.InternalEnd
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.TensorCategory.Module.RegularModuleHom

/-! # An algebra action on a simple with a prescribed internal end

A left action of A on n defines a unital algebra map A → [n,n]. If A
is connected and separable, simplicity of the regular right module makes
the map monic. Isomorphic carriers then make it invertible.
-/

@[expose] public section
noncomputable section

namespace CatLib.MixedGram
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj ModuleInternalHom Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Action
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
    [MonoidalLeftAction C N] {A H : C} [MonObj A] {n : N}

/-- Transposition of an action into the representing internal end. -/
theorem action_isMonHom [ModObj A n] (h : ModuleInternalHom C n n H) :
    letI : MonObj H := (endAlgebra h).mon
    IsMonHom (h.homEquiv.symm γ[A,n]) := by
  let : MonObj H := (endAlgebra h).mon
  have apply_eq {T : C} (q : T ⟶ H) : h.homEquiv q = q ⊵ₗ n ≫ h.eval := h.homEquiv_eq q
  let f := h.homEquiv.symm γ[A,n]
  have ef : f ⊵ₗ n ≫ h.eval = γ[A,n] := (h.homEquiv_eq f).symm.trans
    (h.homEquiv.apply_symm_apply _)
  have mul : μ[A] ≫ f = (f ⊗ₘ f) ≫ composition h h h := by
    apply h.homEquiv.injective
    rw [apply_eq, apply_eq, comp_actionHomLeft, comp_actionHomLeft, Category.assoc,
      Category.assoc, composition_eval, ef, ModObj.mul_smul]
    have nat : (f ⊗ₘ f) ⊵ₗ n ≫ (αₗ H H n).hom =
        (αₗ A A n).hom ≫ (f ⊙ₗₘ f ⊵ₗ n) := by
      simpa only [actionHom_id] using actionAssocIso_hom_naturality f f (𝟙 n)
    rw [reassoc_of% nat, actionHom_def', Category.assoc, ← action_exchange_assoc,
      ← actionHomRight_comp_assoc, ef]
  refine ⟨?_, mul⟩
  · change η[A] ≫ f = identity h
    apply h.homEquiv.injective
    rw [apply_eq, apply_eq, comp_actionHomLeft, Category.assoc, ef,
      ModObj.one_smul, identity_eval]

/-- A module structure is determined by its structure morphism. -/
theorem action_ext (a b : ModObj A n) (h : a.smul = b.smul) : a = b := by
  cases a
  cases b
  congr

/-- Evaluation and transposition identify all algebra maps to an internal
end with actions on the represented object, without simplicity assumptions. -/
def homActionEquiv (B : Mon C) (h : ModuleInternalHom C n n H) :
    (B ⟶ endAlgebra h) ≃ ModObj B.X n where
  toFun f := by
    let : ModObj (endAlgebra h).X n :=
      { smul := h.eval
        one_smul := identity_eval h
        mul_smul := composition_eval h h h }
    exact Mod.scalarRestriction f.hom n
  invFun a := by
    letI := a
    let f : B.X ⟶ (endAlgebra h).X := h.homEquiv.symm a.smul
    let : IsMonHom f := action_isMonHom h
    exact Mon.Hom.mk f
  left_inv f := by
    apply Mon.Hom.ext
    change h.homEquiv.symm (f.hom ⊵ₗ n ≫ h.eval) = f.hom
    exact h.homEquiv.symm_apply_eq.mpr (h.homEquiv_eq f.hom).symm
  right_inv a := by
    apply action_ext
    change h.homEquiv.symm a.smul ⊵ₗ n ≫ h.eval = a.smul
    exact (h.homEquiv_eq _).symm.trans (h.homEquiv.apply_symm_apply _)

end Action

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Every algebra map from a connected separable algebra to a connected
algebra is monic on carriers. Its kernel as a right `A`-module is zero
by simplicity of the regular module and preservation of the unit. -/
theorem mono_of_connected (A B : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    (cb : Module.finrank k (𝟙_ C ⟶ B.X) = 1) (f : A.X ⟶ B.X) [IsMonHom f] : Mono f := by
  let R := RightModules.regular A.X
  let : Simple R := RightModules.simple_regular_of_finrank_one k A.X
    (RightModules.semisimple_of_fusion k sep _) conn
  let S := (RightModules.restrictScalars f).obj (RightModules.regular B.X)
  let g : R ⟶ S := ⟨f, by
    change f ▷ A.X ≫ B.X ◁ f ≫ μ[B.X] = μ[A.X] ≫ f
    rw [IsMonHom.mul_hom, MonoidalCategory.tensorHom_def, Category.assoc]⟩
  have ng : g ≠ 0 := by
    intro eq
    have z : f = 0 := congrArg (fun t : R ⟶ S => t.f) eq
    have u := IsMonHom.one_hom f
    rw [z, comp_zero] at u
    have zero : IsZero B.X := by
      apply IsZero.of_epi_eq_zero (λ_ B.X).hom
      rw [← MonObj.one_mul, ← u, MonoidalPreadditive.zero_whiskerRight, zero_comp]
    let : Subsingleton (𝟙_ C ⟶ B.X) := ⟨fun a b => zero.eq_of_tgt a b⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans cb)
  let := mono_of_nonzero_from_simple ng
  exact inferInstanceAs (Mono ((rightModuleMonad A.X).forget.map g))

/-- Postcomposition by an algebra map embeds `Hom(X, A.X)` into
`Hom(X, B.X)`. In particular, every simple multiplicity is monotone. -/
theorem multiplicity_le (A B : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    (cb : Module.finrank k (𝟙_ C ⟶ B.X) = 1) (f : A ⟶ B) (X : C) :
    Module.finrank k (X ⟶ A.X) ≤ Module.finrank k (X ⟶ B.X) := by
  let := mono_of_connected k A B sep conn cb f.hom
  exact LinearMap.finrank_le_finrank_of_injective (f := Linear.rightComp k X f.hom)
    fun _ _ h => (cancel_mono f.hom).mp h

/-- Equal carriers suffice for invertibility of an algebra map from a
connected separable algebra. No braiding or commutativity is required. -/
theorem isIso_of_same_carrier (A B : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    (e : A.X ≅ B.X) (f : A.X ⟶ B.X) [IsMonHom f] : IsIso f := by
  have cb := (Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq.symm.trans conn
  let := mono_of_connected k A B sep conn cb f
  let := (LocallyFinite.finite_length (k := k) A.X).isIso_of_mono (f ≫ e.inv)
  exact (isIso_comp_right_iff f e.inv).mp inferInstance

/-- A unital map between these two algebras induces an algebra isomorphism. -/
theorem algebra_iso_of_same_carrier (A B : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    (e : A.X ≅ B.X) (f : A.X ⟶ B.X) [IsMonHom f] : Nonempty (A ≅ B) := by
  let := isIso_of_same_carrier k A B sep conn e f
  exact ⟨Mon.mkIso (asIso f) (IsMonHom.one_hom f) (IsMonHom.mul_hom f)⟩

/-- For the same carrier, counting algebra homomorphisms is equivalent
to counting algebra isomorphisms, including all automorphisms. -/
def isoHomEquiv (A B : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    (e : A.X ≅ B.X) : (A ≅ B) ≃ (A ⟶ B) where
  toFun a := a.hom
  invFun f := by
    let : IsIso ((Mon.forget C).map f) := isIso_of_same_carrier k A B sep conn e f.hom
    let := isIso_of_reflects_iso f (Mon.forget C)
    exact asIso f
  left_inv a := Iso.ext rfl
  right_inv _ := rfl

variable {N : Type*} [Category* N] [MonoidalLeftAction C N]

/-- A left A-action on n identifies A with the end algebra whenever
their underlying objects are isomorphic. -/
theorem internal_end_iso_of_action (A : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
    {n : N} [ModObj A.X n] {H : C} (h : ModuleInternalHom C n n H)
    (e : A.X ≅ H) : Nonempty (A ≅ endAlgebra h) := by
  let f : A.X ⟶ (endAlgebra h).X := h.homEquiv.symm γ[A.X,n]
  let : IsMonHom f := action_isMonHom h
  exact algebra_iso_of_same_carrier k A (endAlgebra h) sep conn e f

end CatLib.MixedGram
