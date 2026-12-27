/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:21:26 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.ScalarForms

/-!
# Compatibility of change of field with superization

Ordinary Witt classes transport along two embeddings of a common
algebraically closed field. On super-Witt classes the same operation
respects relative centers, since each has a minimal extension by an
ordinary center. The dimension test below makes the square commute.

Part of the super-Witt kernel theorem in quantum-topology 4934c65,
R0765, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ScalarExtension
attribute [local instance] Abelian.hasFiniteBiproducts ScalarExtension.linear
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

/-- A nondegenerate factor of half the dimension leaves precisely the
fermionic center as its centralizer. -/
theorem baseChange_eq_of_dimension {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {U : Witt.Model k} {Y : Model k} (i : LinearBraidedEmbedding k U.C Y.C)
    (dim : fusionGlobalFPDim (C := Y.C) k = fusionGlobalFPDim (C := U.C) k * 2) :
    baseChange k (Witt.classOf U) = classOf Y := by
  let := SimpleClass.fintype k Y.C
  let := SimpleClass.fintype k U.C
  let := SimpleClass.fintype k (SVec k)
  let S := FusionImage.classes k i.F i.ff
  let T := (⊤ : ClosedSimpleClasses k Y.C).centralizer
  have eq : T = S.centralizer := by
    have le : T ≤ S.centralizer := ClosedSimpleClasses.centralizer_antitone le_top
    by_contra ne
    have bad := mul_lt_mul_of_pos_left
      (ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne le ne)) S.fpDim_pos
    rw [S.fpDim_mul_centralizer_of_nondegenerate (FusionImage.nondegenerate_image k i.F i.ff U.nd),
      show T = _ from Y.transparent_eq, FusionImage.fpDim, FusionImage.fpDim, SVec.globalFPDim,
      dim] at bad
    exact (lt_irrefl _) bad
  apply baseChange_eq_of_centralizer i
  intro W
  rw [← Y.base_mem,show (⊤ : ClosedSimpleClasses k Y.C).centralizer = _ from eq]
  exact FusionImage.centralizer_property k i.F i.ff W

section
variable {K L M : Type} [Field K] [Field L] [Field M] [IsAlgClosed K] [IsAlgClosed L]
    [IsAlgClosed M] [CharZero K] [CharZero L] [CharZero M] [Algebra K L] [Algebra K M]

namespace Realization
open Witt.ChangeField
attribute [local instance] extended

theorem ordinary (U : Witt.Model L) :
    ∃ V : Witt.Model M, Nonempty (BraidedScalarComparison K L M U.C V.C) ∧
      fusionGlobalFPDim (C:=V.C) M = fusionGlobalFPDim (C:=U.C) L ∧
      transport K L M (Witt.classOf U) = Witt.classOf V := by
  obtain ⟨T,⟨e⟩⟩ := exists_form (K:=K) L U
  let := extended M T
  let c : BraidedScalarComparison K L M U.C (ScalarExtension K M T.C) :=
    { B := T.C, left := e, right := .refl }
  exact ⟨Witt.ChangeField.model M T,⟨c⟩,
    (properties L M (X:=T) (Y:=U) e).1,transport_class L M (X:=T) (Y:=U) e⟩

def ordinaryComparison : Witt.Comparison K L M where
  equiv := transport K L M
  ordinary := ordinary

end Realization
end

namespace Realization
universe u
variable {K : Type} [Field K] [IsAlgClosed K]
    {L : Type u} {M : Type*} [Field L] [Field M]
    [IsAlgClosed L] [IsAlgClosed M] [CharZero L] [CharZero M]
    [Algebra K L] [Algebra K M] (g : Witt.Comparison K L M)

/-- A minimal extension transports to a minimal extension with the
expected ordinary Witt class. -/
theorem minimal {X : Model L} {U : Witt.Model L} (x : Realization K M X)
    (j : LinearBraidedEmbedding L X.C U.C) (h : IsMinimalExtension X U j) :
    ∃ (V : Witt.Model M) (i : LinearBraidedEmbedding M x.model.C V.C),
      IsMinimalExtension x.model V i ∧ g.equiv (Witt.classOf U) = Witt.classOf V := by
  obtain ⟨V,⟨c⟩,dim,eq⟩ := g.ordinary U
  obtain ⟨i,_⟩ := x.compare.embedding c j
  refine ⟨V,i,(isMinimalExtension_iff i).mpr ?_,eq⟩
  rw [← x.dim,(isMinimalExtension_iff j).mp h,dim]

theorem of_complement {U : Witt.Model L} [Fintype (SimpleClass U.C)]
    (j : LinearBraidedEmbedding L (SVec L) U.C)
    (x : Realization K M (Complement.model j U.nd)) :
    baseChange M (g.equiv (Witt.classOf U)) = classOf x.model := by
  let P := (Complement.sub j).property
  let a : LinearBraidedEmbedding L (Complement.model j U.nd).C U.C :=
    { F := P.ι, ff := Functor.FullyFaithful.ofFullyFaithful P.ι }
  obtain ⟨V,i,hi,e⟩ := x.minimal (U:=U) g a
    ((isMinimalExtension_iff _).mpr (Complement.fpDim j U.nd))
  rw [e,baseChange_of_minimalExtension i hi]

include g in
theorem zero {B : Type (u+1)} [Category.{u} B] [FusionCategory L B] (t : Over L B)
    (x : Realization K M t.center) : classOf x.model = 0 := by
  let := FusionCategory.center L B
  let := BraidedFusionCategory.ofExisting L (Center B)
  let := FiniteAbelianCategory.finite_simples (k := L) (C := Center B)
  let := Fintype.ofFinite (SimpleClass (Center B))
  rw [← of_complement (U:=Witt.center L B) g t.j x,Witt.center_zero,map_zero,map_zero]

theorem tensorSVec (U : Witt.Model L) (x : Realization K M U.tensorSVec) :
    baseChange M (g.equiv (Witt.classOf U)) = classOf x.model := by
  obtain ⟨V,⟨c⟩,dim,eq⟩ := g.ordinary U
  let := U.tensorSVec.fusion
  obtain ⟨i,_⟩ := c.embedding x.compare U.tensorSVecInclusion
  rw [eq]
  apply baseChange_eq_of_dimension i
  rw [← x.dim,U.tensorSVec_fpDim,dim]

/-- Reverse the comparison, keeping the original two models. -/
def symm {X : Model L} (x : Realization K M X) : Realization K L x.model where
  model := X
  compare := { B := x.compare.B, left := x.compare.right, right := x.compare.left }
  dim := x.dim.symm

variable (f : ∀ X : Model L, Realization K M X)

/-- Any family of realizations along the same two embeddings descends to
an additive map on super-Witt classes. -/
def hom : SuperWittGroup L →+ SuperWittGroup M :=
  descend (fun X => classOf (f X).model) {
    equiv X Y e := of_equivalence ((f X).equiv (f Y) e).some
    add X Y Z p := ((f X).product (f Y) (f Z) p).some.add
    zero _ _ _ t := zero g t (f t.center) }

@[simp] theorem hom_classOf (X : Model L) :
    hom g f (classOf X) = classOf (f X).model := descend_classOf _ _ X

theorem natural :
    (hom g f).comp (baseChange L) = (baseChange M).comp (g.equiv).toAddMonoidHom := by
  apply Witt.hom_ext
  intro U
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, baseChange_classOf, hom_classOf]
  exact (tensorSVec g U (f _)).symm

theorem map_baseChange (a : WittGroup L) :
    hom g f (baseChange L a) = baseChange M (g.equiv a) :=
  DFunLike.congr_fun (natural g f) a

end Realization
end CatLib.SuperWitt
