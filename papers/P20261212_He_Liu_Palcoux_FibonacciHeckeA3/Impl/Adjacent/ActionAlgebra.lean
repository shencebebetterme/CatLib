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

namespace CatLib.MoritaClassification.Actions
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj ModuleInternalHom Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Action
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
    [MonoidalLeftAction C N] {A H : C} [MonObj A] {n : N} [ModObj A n]

/-- Transposition of an action into the representing internal end. -/
theorem action_isMonHom (h : ModuleInternalHom C n n H) :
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

end Action

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Equal carriers suffice for invertibility of an algebra map from a
connected separable algebra. No braiding or commutativity is required. -/
theorem algebra_iso_of_same_carrier (A B : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1)
    (e : A.X ≅ B.X) (f : A.X ⟶ B.X) [IsMonHom f] : Nonempty (A ≅ B) := by
  let R := RightModules.regular A.X
  let : Simple R := RightModules.simple_regular_of_finrank_one ℂ A.X
    (RightModules.semisimple_of_fusion ℂ sep _) conn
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
    let : Subsingleton (𝟙_ C ⟶ A.X) := ⟨fun a b => (zero.of_iso e).eq_of_tgt a b⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := ℂ)).symm.trans conn)
  let := mono_of_nonzero_from_simple ng
  let : Mono f := inferInstanceAs (Mono ((rightModuleMonad A.X).forget.map g))
  let := (LocallyFinite.finite_length (k := ℂ) A.X).isIso_of_mono (f ≫ e.inv)
  let : IsIso f := (isIso_comp_right_iff f e.inv).mp inferInstance
  exact ⟨Mon.mkIso (asIso f) (IsMonHom.one_hom f) (IsMonHom.mul_hom f)⟩

variable {N : Type*} [Category* N] [MonoidalLeftAction C N]

/-- A left A-action on n identifies A with the end algebra whenever
their underlying objects are isomorphic. -/
theorem internal_end_iso_of_action (A : Mon C)
    (sep : IsSeparableAlgebraObject A.X) (conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1)
    {n : N} [ModObj A.X n] {H : C} (h : ModuleInternalHom C n n H)
    (e : A.X ≅ H) : Nonempty (A ≅ endAlgebra h) := by
  let f : A.X ⟶ (endAlgebra h).X := h.homEquiv.symm γ[A.X,n]
  let : IsMonHom f := action_isMonHom h
  exact algebra_iso_of_same_carrier A (endAlgebra h) sep conn e f

end CatLib.MoritaClassification.Actions
