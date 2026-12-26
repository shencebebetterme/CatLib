/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:00:59 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Functors
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # Finiteness of positive maps of Grothendieck rings

The positive cone of `K₀(C)` consists of classes of objects. Any unital
ring homomorphism carrying this cone into the positive cone preserves
FP dimensions by uniqueness of the nonnegative character. This bounds
its entire matrix, without requiring a lift to a tensor functor.

See Etingof, Nikshych and Ostrik, *On fusion categories*, the discussion
of Theorem 2.31, and EGNO, *Tensor Categories*, Proposition 3.3.13.
-/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D]

/-- A map preserves the effective cone if every `[X]` is sent to some `[Y]`. -/
def PreservesEffective (f : GrothendieckRing C →+* GrothendieckRing D) : Prop :=
  ∀ X : C, ∃ Y : D, f (of X) = of Y

variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]

/-- The ring homomorphism `[X] ↦ [F X]` induced by an exact tensor functor. -/
def mapTensor : GrothendieckRing C →+* GrothendieckRing D :=
  ModularDimension.pullCharacter F (RingHom.id _)

@[simp] theorem mapTensor_of (X : C) : mapTensor F (of X) = of (F.obj X) :=
  by simp [mapTensor,ModularDimension.pullCharacter]

theorem mapTensor_preservesEffective : PreservesEffective (mapTensor F) :=
  fun X => ⟨_,mapTensor_of F X⟩

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*}
  [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]

/-- Every additive tensor functor out of a fusion category is exact.
Its map on the Grothendieck ring needs no chosen exactness witnesses. -/
def fusionMap (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    GrothendieckRing C →+* GrothendieckRing D := by
  let (X : C) : Projective X := FusionCategory.projective k X
  obtain ⟨_,_⟩ := exact_of_all_projective F
  exact mapTensor F

omit [IsAlgClosed k] in
@[simp] theorem fusionMap_of (F : C ⥤ D) [F.Additive] [F.Monoidal] (X : C) :
    fusionMap k F (of X) = of (F.obj X) := by
  let (X : C) : Projective X := FusionCategory.projective k X
  obtain ⟨_,_⟩ := exact_of_all_projective F
  exact mapTensor_of F X

/-- Two maps out of `K₀(C)` agree if they agree on representatives of simples. -/
theorem ext_of_simple {R : Type*} [Ring R] {f g : GrothendieckRing C →+* R}
    (h : ∀ i : SimpleClass C, f (of i.rep) = g (of i.rep)) : f = g := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  apply DFunLike.ext
  intro x
  rw [← (simpleBasis k).sum_repr x]
  simp only [map_sum,map_zsmul,simpleBasis_apply,h]

/-- A positive unital map preserves the FP dimension of each actual object. -/
theorem PreservesEffective.fpDim {f : GrothendieckRing C →+* GrothendieckRing D}
    (hf : PreservesEffective f) (X : C) : fusionFPCharacter k (f (of X)) = fusionFPDim k X := by
  apply fusionFPDim_unique k ((fusionFPCharacter k).comp f) _ X
  intro i
  obtain ⟨Y,e⟩ := hf i.rep
  rw [RingHom.comp_apply,e,fusionFPCharacter_of]
  exact (TensorCategory.FrobeniusPerron.FPdim_nonneg _)

include k in
/-- The full set of ring homomorphisms preserving effective classes is finite,
including maps for which no categorical lift exists. -/
theorem finite_preservesEffective :
    {f : GrothendieckRing C →+* GrothendieckRing D | PreservesEffective f}.Finite := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite (SimpleClass D)
  let S := {f : GrothendieckRing C →+* GrothendieckRing D // PreservesEffective f}
  let Y (f : S) (i : SimpleClass C) := (f.property i.rep).choose
  have image (f : S) (i : SimpleClass C) : f.val (of i.rep) = of (Y f i) :=
    (f.property i.rep).choose_spec
  let M (f : S) (i : SimpleClass C) (j : SimpleClass D) :
      Fin (⌊fusionFPDim k i.rep⌋₊ + 1) :=
    ⟨Module.finrank k (j.rep ⟶ Y f i), by
      have d := f.property.fpDim k i.rep
      rw [image,fusionFPCharacter_of] at d
      exact Nat.lt_succ_of_le (Nat.le_floor ((multiplicity_le_fpDim k _ j).trans_eq d))⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective M
  intro f g e
  apply Subtype.ext
  apply ext_of_simple k
  intro i
  rw [image,image,of_eq_sum_simples k (Y f i),of_eq_sum_simples k (Y g i)]
  apply Finset.sum_congr rfl
  intro j _
  have a : Module.finrank k (j.rep ⟶ Y f i) = Module.finrank k (j.rep ⟶ Y g i) :=
    congrArg Fin.val (congrFun (congrFun e i) j)
  rw [a]

/-- Only finitely many homomorphisms `K₀(C) → K₀(D)` come from tensor
functors. The quantifier ranges over functors and their tensor structures. -/
theorem finite_fusionMaps :
    {f : GrothendieckRing C →+* GrothendieckRing D |
      ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Monoidal), fusionMap k F = f}.Finite := by
  apply (finite_preservesEffective (C := C) (D := D) k).subset
  rintro _ ⟨F,_,_,rfl⟩ X
  exact ⟨F.obj X,fusionMap_of k F X⟩

/-- The coefficient of `[S]` in `[X]` is the dimension of `Hom(S,X)`. -/
theorem repr_of [Fintype (SimpleClass C)] (X : C) (i : SimpleClass C) :
    (simpleBasis k).repr (of X) i = (Module.finrank k (i.rep ⟶ X) : ℤ) := by
  rw [of_eq_sum_simples k X]
  simp only [← simpleBasis_apply k,map_sum,map_zsmul,Module.Basis.repr_self,
    Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply]
  simp

/-- For linear tensor functors, equality on `K₀` is equivalent to a natural
isomorphism of the underlying functors. Tensor compatibility is a separate condition. -/
theorem fusionMap_eq_iff (F G : C ⥤ D) [F.Additive] [F.Monoidal] [F.Linear k]
    [G.Additive] [G.Monoidal] [G.Linear k] :
    fusionMap k F = fusionMap k G ↔ Nonempty (F ≅ G) := by
  constructor
  · intro h
    let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
    let := Fintype.ofFinite (SimpleClass D)
    refine ⟨isoOfTensorFunctorMultiplicities k F G ?_⟩
    funext i j
    apply Fin.ext
    have e : of (F.obj i.rep) = of (G.obj i.rep) := by
      rw [← fusionMap_of k,← fusionMap_of k,h]
    have a := congrArg (fun x => (simpleBasis k).repr x j) e
    rw [repr_of,repr_of] at a
    exact Int.ofNat_inj.mp a
  · rintro ⟨e⟩
    apply ext_of_simple k
    intro i
    rw [fusionMap_of,fusionMap_of]
    exact of_iso (e.app i.rep)

end CatLib.GrothendieckRing
