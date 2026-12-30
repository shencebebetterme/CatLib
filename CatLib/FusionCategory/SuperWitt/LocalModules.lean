/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:12:32 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Condensation
public import CatLib.FusionCategory.SuperWitt.RelativeProduct

/-! # Concrete local modules for super-Witt condensation

The complement in the relative center is the essential image of the
canonical braided functor on local modules. The relative center imposes
no additional condition on this image, since it already centralizes
the induction of every object and hence that of every transparent one.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter CentralCondensation LocalModules
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Model k)
  (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

/-- The comparison uses the original relative tensor product and the
canonical central lift of local modules. -/
def localEquivalence :
    letI := h.1.1
    letI := braidedFusion k A h
    letI := (braidedFusion k A h).rigid
    LinearBraidedEquivalence k (LocalModules A) (X.condense A h).C := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let := FusionCategory.center k (RightModules A)
  let := BraidedFusionCategory.ofExisting k (Center (RightModules A))
  let T := modulesOver X A h
  let S := Complement.sub T.j
  let a := inductionSubcategory X A h
  let := SimpleClass.fintype k T.center.C
  let j : LinearBraidedEmbedding k (LocalModules A) (Center (RightModules A)) :=
    { F := centerEmbedding A
      additive := centerEmbeddingAdditive k A
      linear := centerEmbeddingLinear k A
      ff := centerEmbeddingFullyFaithful A }
  have inc (M : LocalModules A) : S.property (j.F.obj M) :=
    (Complement.mem T.j _).mpr fun V =>
      (induction_centralizes_local A (X.reverse.base.F.obj V) M).symm
  refine (j.restrict S.property inc).equivToImage a.image.centralizer.property ?_
  intro W
  rw [a.mem, j.restrict_essImage]
  exact (forall_congr' fun V =>
    (centralizes_map_iff S.property.ι (a.j.F.obj V) W).symm).trans
      (local_essImage_iff A W.obj).symm

end CatLib.SuperWitt
