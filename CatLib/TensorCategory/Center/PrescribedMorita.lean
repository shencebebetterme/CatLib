/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:12:28 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteMoritaCriterion
public import CatLib.TensorCategory.Module.MoritaWitness
public import CatLib.TensorCategory.Module.MoritaReverse
public import CatLib.TensorCategory.Center.CanonicalDescent

/-! # Realizing a prescribed equivalence of centers by an exact module category -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [Category* B] [FiniteTensorCategory k B]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]

variable {I : B ⥤ Center B} (a : Center.forget B ⊣ I)
    (E : LinearBraidedEquivalence k (Center B) (Center C))
    {A : Mon C} [Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A))]
    (p : (Center.forget C).mapMon.obj (transportedAlgebra a E) ⟶ A) [Epi p.hom]

local notation "R" => RightModules A.X
local notation "D" => DualModuleCategory C (RightModules A.X) k

set_option backward.isDefEq.respectTransparency false

/-- A marked Morita realization. The right tensor action is specified by
an equivalence with the reversed dual. Its lift is compared with the given
equivalence after transport by the left central action. -/
def Realized (H : LinearBraidedEquivalence k (Center B) (Center C)) : Prop :=
  ∃ (M : Type (max u v)) (_ : Category.{v} M) (_ : Abelian M) (_ : Linear k M)
    (_ : MonoidalLeftAction C M) (_ : LinearModuleCategory C M k)
    (_ : FiniteAbelianCategory k M) (_ : IsExactModuleAction C M)
    (_ : IsIndecomposableModuleCategory k C M) (hf : IsFaithfulModuleCategory C M)
    (P : B ⥤ (DualModuleCategory C M k)ᴹᵒᵖ) (_ : P.Monoidal) (_ : P.IsEquivalence)
    (_ : P.Additive) (_ : P.Linear k),
    (H.trans (moduleCenterEquivalence k hf)).Isomorphic (FusionCenter.linearMapEquivalence P)

include p in
theorem realize_quotient (nz : ¬ IsZero A.X) : Realized E := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := Bimodule.linearModuleCategory k A
  let := Bimodule.finiteTensorOfSimple k A
  let := FiniteTensorCategory.reverseTensor k (DualModuleCategory C R k)
  let := finiteTensor k C
  let (X : C) : PreservesFiniteColimits (actionLeft R X) := (actionLeft_exact X).2
  let h := faithful_modules k A nz
  let F := centerAction C R k
  let G := CenterOpposite.functor (DualModuleCategory C R k)
  let : F.IsEquivalence := centerActionIsEquivalenceOfFaithful k h
  let K := E.trans (moduleCenterEquivalence k h)
  let P := FullCenter.ofAdjunction A.X (finiteAdjunction k C).2
  let b := (finiteAdjunction k (DualModuleCategory C R k)).2
  let c := (finiteAdjunction k (D)ᴹᵒᵖ).2
  let j := fullCenterMap a E p P
  have : Mono j.hom := fullCenterMap_mono a E p P nz
  let i : F.mapMon.obj (Mon.mk P.obj) ⟶ TensorFunctor.inducedUnitAlgebra b :=
    { hom := FullCenter.canonicalComparison k P b }
  let t : G.mapMon.obj (TensorFunctor.inducedUnitAlgebra b) ⟶ TensorFunctor.inducedUnitAlgebra c :=
    { hom := CenterOpposite.comparison b c }
  let m := G.mapMon.map (F.mapMon.map j ≫ i) ≫ t
  have : Mono m.hom := by
    change Mono (G.map (F.map j.hom ≫ FullCenter.canonicalComparison k P b) ≫
      CenterOpposite.comparison b c)
    infer_instance
  let e : transportedAlgebra a K ≅ G.mapMon.obj (F.mapMon.obj (transportedAlgebra a E)) :=
    (Functor.mapMonCompIso (F := E.equiv.functor) (G := F ⋙ G)).app (TensorFunctor.inducedUnitAlgebra a) ≪≫
      (Functor.mapMonCompIso (F := F) (G := G)).app (transportedAlgebra a E)
  let : Mono (e.hom ≫ m).hom := inferInstanceAs (Mono (e.hom.hom ≫ m.hom))
  obtain ⟨Q,mon,eqv,add,lin,w⟩ := induced_of_canonical_embedding a K c (e.hom ≫ m)
  let : Q.asEquivalence.functor.Monoidal := mon
  let : Q.asEquivalence.functor.Linear k := lin
  let dual := MoritaDualEquivalence.ofReverse (C := C) (M := R) k Q.asEquivalence
  have ex := Bimodule.exact_of_simple k A
  exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ex,dual.indecomposable_of_finiteTensor ex,h,Q,mon,eqv,add,lin,w⟩

/-- Davydov–Nikshych, Theorem 4.1, surjectivity in the exact module
description. The proof uses a simple quotient of the transported algebra,
so no decomposition of that algebra into exact blocks is needed. -/
theorem realize : Realized E := by
  let j := (finiteAdjunction k B).2
  obtain ⟨T,q,ep,nz,simple⟩ := exists_simple_transported_quotient j E
  exact realize_quotient j E q nz

end CatLib.CentralEnd
