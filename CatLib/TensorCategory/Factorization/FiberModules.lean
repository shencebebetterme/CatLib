/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:08:32 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.FiberPartner
public import CatLib.CategoryTheory.Abelian.TensorAdjunction

/-! # A fiber functor on the dual at the prescribed algebra of the second factor -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory FiniteTensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u

open FiniteFiberFunctor ModuleInternalHom RightModules tensorByBimodule
attribute [local instance] Bimodule.linearModuleCategory
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] (P : FiniteFiberFunctor k C)

/-- The internal Hom from the line in the standard fiber module. -/
def lineHom (x : P.Vec) :=
  (exists_rep (C:=C) k (Vec.line P) x).choose_spec.some

/-- The internal endomorphism algebra of the line. -/
def lineAlgebra : Mon C := endAlgebra (lineHom P (Vec.line P))

/-- The fiber module is presented by right modules over this particular algebra. -/
def linePresentation : ModuleEquivalence C P.Vec (RightModules (lineAlgebra P).X) := by
  have sep : IsSeparator (Vec.line P) := FiniteEilenbergWatts.regular_isSeparator (A:=k)
  let : Projective (Vec.line P) := FiniteVectorSpaces.projective k _
  let := preservesFiniteColimits_of_projective (lineHom P)
  exact reconstructionOfGenerator (lineHom P) (generator_of_separator (lineHom P) sep)

variable [IsAlgClosed k] {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Monoidal] [j.Additive] [IsTensorFunctor k j] [j.Full]
    (D : FiniteFiberFunctor k A)
set_option quotPrecheck false

include D in
/-- Inducing the algebra presentation of Vec along the second inclusion
gives a specific module whose dual admits a fiber functor. -/
theorem Exact.fiber_on_modules (h : Exact (k:=k) i j) (R : Mon C)
    (F : ModuleEquivalence C P.Vec (RightModules R.X)) :
    letI := RightModules.finiteAbelian_of_preservesFiniteColimits k (j.mapMon.obj R).X
    letI := Bimodule.linearModuleCategory k (j.mapMon.obj R)
    ∃ (E : Type (u+1)) (_ : Category.{u} E) (_ : FiniteTensorCategory k E)
      (_ : DualModel k B (RightModules (j.mapMon.obj R).X) E),
      Nonempty (FiniteFiberFunctor k Eᴹᵒᵖ) := by
  let W := RightModules (j.mapMon.obj R).X
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (j.mapMon.obj R).X
  let := Bimodule.linearModuleCategory k (j.mapMon.obj R)
  let := Bimodule.linearModuleCategory k R
  have tc := (Vec.indecomposable P).transitive k (Vec.exact P)
  have tb := h.module_transitive R (DualModel.move_transitive F tc)
  let : F.toFunctor.asEquivalence.functor.Linear k := ModuleFunctor.linearOfAction k F.toModuleFunctor
  let : (CategoryTheory.Equivalence.refl : A ≌ A).functor.Linear k :=
    (inferInstance : (𝟭 A).Linear k)
  let V := (h.moduleProduct i j R).ofEquivalences (CategoryTheory.Equivalence.refl : A ≌ A)
    F.toFunctor.asEquivalence
  have nw : ∃ x : W, ¬ IsZero x := ⟨_,slice_nonzero (T:=V) (Vec.nonzero P)⟩
  have ex := ModuleWeight.exact k tb
  obtain ⟨E,_,_,b,_⟩ := DualModel.exists_evaluation ex (tb.indecomposable k) nw
  let J := F.toFunctor ⋙ laxImage j R
  let e (x : P.Vec) : (slice V).obj x ≅ J.obj x :=
    (actionRight B (J.obj x)).mapIso (Functor.Monoidal.εIso i).symm ≪≫ λₗ[B] _
  have reg := line_orbit P i V (fun X x => ⟨(actionLeft W (i.obj X)).mapIso (e x)⟩)
  obtain ⟨G,_,_,_⟩ := regular_restriction b ex i reg
  exact ⟨E,inferInstance,inferInstance,b,⟨pullFiber G D⟩⟩

/-- Existence of a fiber functor on the tensor reverse of the dual at
modules over the induced algebra of the line. -/
def FiberAtLine (j : C ⥤ B) [j.Monoidal] : Prop :=
  letI := RightModules.finiteAbelian_of_preservesFiniteColimits k
    (j.mapMon.obj (lineAlgebra P)).X
  letI := Bimodule.linearModuleCategory k (j.mapMon.obj (lineAlgebra P))
  ∃ (E : Type (u+1)) (_ : Category.{u} E) (_ : FiniteTensorCategory k E)
    (_ : DualModel k B (RightModules (j.mapMon.obj (lineAlgebra P)).X) E),
    Nonempty (FiniteFiberFunctor k Eᴹᵒᵖ)

include D in
theorem Exact.fiber_at_line (h : Exact (k:=k) i j) : FiberAtLine P j :=
  h.fiber_on_modules P D (lineAlgebra P) (linePresentation P)

end CatLib.FiniteFactorization
