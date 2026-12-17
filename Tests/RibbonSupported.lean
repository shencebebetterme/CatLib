/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:52:20 +08:00
-/
import CatLib.TensorCategory.Ribbon.Supported

/-! # Fusion categories on finite support inside a semisimple ribbon category -/

open CatLib CategoryTheory MonoidalCategory
noncomputable section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [IsTensorCategory k C] (S : Set (SimpleClass C)) [Finite S]
  (ss : ∀ X : C, IsFiniteSemisimple X) (h : simpleSupport.Closed S) (r : RibbonStructure C)

local notation "D" => ObjectProperty.FullSubcategory (simpleSupport S)

include h ss r in
example : RibbonFusionCategory k (D) := simpleSupport.ribbonFusion k S ss h r

include ss in
example : S ≃ SimpleClass (D) := simpleSupport.labelEquiv S ss

example (i : S) : ((simpleSupport.labelEquiv S ss i).rep).obj ≅ i.val.rep :=
  simpleSupport.labelIso S ss i

example (X : D) (f : X ⟶ X) :
    letI := simpleSupport.ribbonFusion k S ss h r
    ((RibbonCategory.ribbon (C := D)).trace f).asHom.hom = (r.trace f.hom).asHom :=
  simpleSupport.trace k S ss h r f

section
variable {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ S)
  (V : I → C) (p : ∀ i, (e i).val.rep ≅ V i) (a : k) (M : Matrix I I k)
  (links : ∀ i j, a • (r.trace (doubleBraiding (V i) (V j)).hom).asHom =
    M i j • 𝟙 (𝟙_ C))

include ss h p links in
example (hu : IsUnit M) : ModularTensorCategory k (D) :=
  simpleSupport.modular k S ss h r e V p a M links hu

end

#print axioms simpleSupport.Closed.ofRange
#print axioms simpleSupport.labelEquiv
#print axioms simpleSupport.ribbonFusion
#print axioms simpleSupport.trace_eq_smul_iff
#print axioms simpleSupport.smul_sMatrix_eq
#print axioms simpleSupport.modular
