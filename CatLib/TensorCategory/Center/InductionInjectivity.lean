/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:40:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Reconstruction
public import CatLib.TensorCategory.Module.InducedUnitTransport
public import CatLib.TensorCategory.Center.InductionRealization

/-! # The induced stabilizer element determines the exact module category -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open FusionCenter MonoidallyIsomorphic BraidedAutEquivClass
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C] [BraidedCategory C]
    {M N : Type*} [Category.{v} M] [Category.{v} N] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C N] [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
set_option backward.isDefEq.respectTransparency false

section
variable {B D : Type*} [Category* B] [Category* D] [MonoidalCategory B] [MonoidalCategory D]

theorem forget_exchanged_square (V : Center B ≌ Center B) [V.functor.Monoidal]
    (H : Center B ⥤ Center B) [H.Monoidal]
    (J : Center B ⥤ Center D) [J.Monoidal] (T : B ⥤ D) [T.Monoidal] [T.IsEquivalence]
    (s : MonoidallyIsomorphic (H ⋙ mapEquivalence T) (V.functor ⋙ J)) :
    letI := V.inverseMonoidal
    MonoidallyIsomorphic (J ⋙ Center.forget D)
      (((V.inverse ⋙ H) ⋙ Center.forget B) ⋙ T) := by
  let := V.inverseMonoidal
  have l : MonoidallyIsomorphic (𝟭 _ ⋙ J) J :=
    ⟨J.leftUnitor,inferInstanceAs (NatTrans.IsMonoidal J.leftUnitor.hom)⟩
  have w : MonoidallyIsomorphic J ((V.inverse ⋙ H) ⋙ mapEquivalence T) :=
    l.symm.trans <| ((counit V).symm.whiskerRight J).trans <| (assoc _ _ _).trans <|
      (s.symm.whiskerLeft _).trans (assoc _ _ _).symm
  exact (w.whiskerRight _).trans <| (assoc _ _ _).trans <|
    ((induction_forget T).whiskerLeft _).trans (assoc _ _ _).symm

end

attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k
local notation "K" => (reverseBraided (A := C) ⋙ J) ⋙ Center.forget (D)
local notation "P" => Center.ofBraided C

variable (a : (reverseBraided (A := C) ⋙ centerAction C M k ⋙
    Center.forget (DualModuleCategory C M k)).IsEquivalence)
    (b : (reverseBraided (A := C) ⋙ centerAction C N k ⋙
    Center.forget (DualModuleCategory C N k)).IsEquivalence)

omit [IsAlgClosed k] in
/-- For a fixed stabilizer symmetry, the induced algebra of the module
action has an expression independent of the module category. -/
theorem adjoint_of_stabilizer (H : LinearBraidedEquivalence k (Center C) (Center C))
    (w : of H = (inductionStabilizer k a).val) :
    let V := (exchange C).asEquivalence
    letI : V.functor.Monoidal := (inferInstance : (exchange C).Monoidal)
    letI := V.inverseMonoidal
    let G := V.inverse ⋙ H.equiv.functor
    letI : G.asEquivalence.functor.Monoidal := (inferInstance : G.Monoidal)
    let z := G.asEquivalence.toAdjunction.comp (CentralEnd.finiteAdjunction k C).2
    Nonempty ((Center.forget C).mapMon.obj (TensorFunctor.inducedUnitAlgebra z) ≅
      ActionEnd.underlying k C M) := by
  let V := (exchange C).asEquivalence
  let : V.functor.Monoidal := (inferInstance : (exchange C).Monoidal)
  let := V.inverseMonoidal
  let G := V.inverse ⋙ H.equiv.functor
  let : G.asEquivalence.functor.Monoidal := (inferInstance : G.Monoidal)
  let z := G.asEquivalence.toAdjunction.comp (CentralEnd.finiteAdjunction k C).2
  let : Functor.IsEquivalence (K) := a
  have s := forget_exchanged_square V H.equiv.functor (J) (K)
    ((inductionStabilizer_eq_iff k a H).mp w)
  obtain ⟨i⟩ := TensorFunctor.induced_of_square (ActionEnd.liftAdj k C M) z (K) s
  exact ⟨(Center.forget C).mapMon.mapIso i⟩

/-- Injectivity in the module presentation of Theorem 4.3. Equality of
the normalized center symmetries forces equivalence of the underlying
exact indecomposable module categories. -/
theorem moduleEquivalence_of_stabilizer
    (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (hx : IsIndecomposableModuleCategory k C M) (hy : IsIndecomposableModuleCategory k C N)
    (w : inductionStabilizer k a = inductionStabilizer k b) :
    Nonempty (ModuleEquivalence C M N) := by
  let H := Quotient.out (inductionStabilizer k a).val
  have u : of H = (inductionStabilizer k a).val := Quotient.out_eq _
  obtain ⟨i⟩ := adjoint_of_stabilizer a H u
  obtain ⟨j⟩ := adjoint_of_stabilizer b H (u.trans (congrArg Subtype.val w))
  obtain ⟨n,nz⟩ := nonzero_of_faithful_functor k (reverseBraided (A := C) ⋙
    centerAction C N k ⋙ Center.forget (DualModuleCategory C N k))
  obtain ⟨r,_⟩ := (LocallyFinite.finite_length (k := k) n).exists_epi_simple nz
  let : Nonempty (SimpleClass N) := ⟨r⟩
  exact ActionEnd.reconstruct ex ey hx hy (i.symm ≪≫ j)

/-- For a factorizable category, equality on the negative section alone
already distinguishes the module classes. -/
theorem moduleEquivalence_of_boundary {B : Type*} [Category* B] [Abelian B] [Linear k B]
    {T : DeligneTensorProduct.{v,max u v} k C C B} (h : IsFactorizable k C T)
    (ex : IsExactModuleAction C M) (ey : IsExactModuleAction C N)
    (hx : IsIndecomposableModuleCategory k C M) (hy : IsIndecomposableModuleCategory k C N)
    (w : restrictionHom k C (inductionStabilizer k a) =
      restrictionHom k C (inductionStabilizer k b)) :
    Nonempty (ModuleEquivalence C M N) :=
  moduleEquivalence_of_stabilizer a b ex ey hx hy (restriction_injective h w)

end CatLib.DualModuleCategory
