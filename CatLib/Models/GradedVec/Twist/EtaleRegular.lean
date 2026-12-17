/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:38:38 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleAlgebra
public import CatLib.Models.GradedVec.Twist.EtaleDimension
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.FusionCategory.AlgebraModuleAction

/-! # Simplicity of the regular module of A(H,F,γ,ε)

A nonzero homogeneous element of a central ideal has a nonzero coordinate.
Translation moves that coordinate to any prescribed frame. Multiplication
by a section supported at its coset then gives the entire homogeneous line.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec FusionCenter Limits
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "Vₚ" => P.diagram

/-- If f_a(x) ≠ 0, every section of degree t supported on xH is a right
multiple of f_a by a section in degree a⁻¹t. -/
theorem single_as_product {a t : G} (f : P.transferFiber a)
    (q : P.activeCosets t) (nz : f.val q.val.out ≠ 0) (r : k) :
    ∃ g : P.transferFiber (a⁻¹*t),
      P.coordinates h n t (P.sectionProduct h (mul_inv_cancel_left a t) f g) =
        Pi.single q r := by
  let x := q.val.out
  let b := a⁻¹*t
  have ha : P.active a x := by_contra fun ne => nz (f.property.1 x ne)
  have hb : P.active b x := by
    rw [active,show b = a⁻¹*t from rfl,map_mul,map_inv]
    exact P.F.mul_mem (P.F.inv_mem ha) q.property
  let d := (P.blockProduct a b x : k) * f.val x
  have nd : d ≠ 0 := mul_ne_zero (P.blockProduct a b x).ne_zero nz
  let v : P.activeCosets b → k := fun z => if z.val = q.val then r / d else 0
  let g := (P.coordinates h n b).symm v
  have val (z : G ⧸ P.H) (hz : P.active b z.out) :
      g.val z.out = if z = q.val then r / d else 0 :=
    congrFun ((P.coordinates h n b).apply_symm_apply v) ⟨z,hz⟩
  refine ⟨g, ?_⟩
  funext z
  change (P.blockProduct a b z.val.out : k) * f.val z.val.out * g.val z.val.out = _
  by_cases ez : z = q
  · subst z
    rw [val _ hb,ite_eq_left rfl,Pi.single_eq_same]
    exact mul_div_cancel₀ r nd
  · have zero : g.val z.val.out = 0 := by
      by_cases hz : P.active b z.val.out
      · rw [val _ hz,ite_eq_right (fun e => ez (Subtype.ext e))]
      · exact g.property.1 _ hz
    rw [zero,mul_zero,Pi.single_eq_of_ne ez]

variable [Fintype G]
local notation "C" => Center (TwistedGradedVec ω h)
local notation "Z" => P.centerObject h n

/-- If f : X → A is a nonzero central map, at every x ∈ G some image
vector has a nonzero x-coordinate. -/
theorem exists_nonzero_at {X : C} (f : X ⟶ Z) (hf : f ≠ 0) (x : G) :
    ∃ (a : G) (v : X.1.obj.obj ⟨a⟩),
      (show P.transferFiber a from f.f.hom.app ⟨a⟩ v).val x ≠ 0 := by
  have exists_val : ∃ (a : G) (v : X.1.obj.obj ⟨a⟩) (y : G),
      (show P.transferFiber a from f.f.hom.app ⟨a⟩ v).val y ≠ 0 := by
    by_contra! all
    apply hf
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply NatTrans.ext
    funext ⟨a⟩
    apply ConcreteCategory.hom_ext
    intro v
    exact Subtype.ext (funext (all a v))
  obtain ⟨a,v,y,hy⟩ := exists_val
  let z := y*x⁻¹
  have p := ConjugationAction.target_eq a z
  refine ⟨_,centralTransport X z p v,?_⟩
  erw [map_centralTransport,P.centerObject_transport]
  change (doubleTheta ω a z x : kˣ).val *
    (show P.transferFiber a from f.f.hom.app ⟨a⟩ v).val (z*x) ≠ 0
  rw [show z*x=y from inv_mul_cancel_right y x]
  exact mul_ne_zero (doubleTheta ω a z x).ne_zero hy

/-- Every nonzero central right-linear map to A is surjective in each degree. -/
theorem surjective_of_right_linear {X : C} (act : X ⊗ Z ⟶ X) (f : X ⟶ Z) (hf : f ≠ 0)
    (comm : f ▷ Z ≫ P.centralMul h n = act ≫ f) (t : G) :
    Function.Surjective (f.f.hom.app ⟨t⟩) := by
  let F : X.1.obj.obj ⟨t⟩ →ₗ[k] P.transferFiber t := (f.f.hom.app ⟨t⟩).hom
  let L := (P.coordinates h n t).toLinearMap.comp F
  have single (q : P.activeCosets t) (r : k) : Pi.single q r ∈ LinearMap.range L := by
    obtain ⟨a,v,hv⟩ := P.exists_nonzero_at h n f hf q.val.out
    obtain ⟨g,hg⟩ := P.single_as_product h n (f.f.hom.app ⟨a⟩ v) q hv r
    let p := mul_inv_cancel_left a t
    let w := pureTensor X.1.obj Vₚ p v g
    have eq := congrArg (fun m : X ⊗ Z ⟶ Z => m.f.hom.app ⟨t⟩ w) comm
    change (P.multiplication h).app _ ((f.f.hom ▷ Vₚ).app _ w) =
      f.f.hom.app _ (act.f.hom.app _ w) at eq
    dsimp only [w] at eq
    erw [whiskerRight_pureTensor,P.multiplication_apply] at eq
    exact ⟨act.f.hom.app _ w,(congrArg (P.coordinates h n t) eq.symm).trans hg⟩
  intro v
  have mem : P.coordinates h n t v ∈ LinearMap.range L := by
    rw [← Finset.univ_sum_single (P.coordinates h n t v)]
    exact Submodule.sum_mem _ (fun q _ => single q _)
  obtain ⟨u,hu⟩ := mem
  exact ⟨u,(P.coordinates h n t).injective hu⟩

attribute [local instance] centerRigid FusionCategory.center
local notation "A" => Mon.X (P.algebra h n)
local notation "R" => RightModules.regular (A)

/-- The regular module A_A is simple in the center. In particular there are
no nonzero proper G-stable graded right ideals. -/
theorem simple_regular [IsAlgClosed k] [CharZero k] : Simple (R) := by
  constructor
  intro M f mono
  constructor
  · intro hf hz
    have iz := IsZero.of_epi_eq_zero f hz
    have eq := (IsZero.iff_id_eq_zero (R)).mp iz
    have e := congrArg (fun m : (R) ⟶ (R) =>
      (show P.transferFiber 1 from m.f.f.hom.app ⟨1⟩ (P.unitSection n)).val 1) eq
    exact ((P.γ 1 1)⁻¹).ne_zero e
  · intro hf
    have nz : f.f ≠ 0 := fun z => hf (Monad.Algebra.Hom.ext z)
    have surj := P.surjective_of_right_linear h n M.a f.f nz (RightModules.hom_comm (A) f)
    have (g : Discrete G) : Epi (f.f.f.hom.app g) :=
      (ModuleCat.epi_iff_surjective _).mpr (surj g.as)
    have ep : Epi f.f.f := (IsFinite k G).ι.epi_of_epi_map (NatTrans.epi_of_epi_app f.f.f.hom)
    have ep' : Epi f.f := (Center.forget _).epi_of_epi_map ep
    have : Epi f := (rightModuleMonad (A)).forget.epi_of_epi_map ep'
    exact isIso_of_mono_of_epi f

end CatLib.TwistedEtaleDatum
