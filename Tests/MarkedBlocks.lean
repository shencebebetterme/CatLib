import CatLib.TQFT.MarkedBlocks
import CatLib.TQFT.Vacuum
import CatLib.TQFT.HandleChoices

/-! Changes of handle and the incoming leg of a three-point sphere. -/

open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor CatLib.TQFT CatLib.FusionCenter
noncomputable section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C

example (H K : C) (h : H ≅ K) (g : ℕ) (A : List L) :
    surfaceBlock H g (A.map SimpleClass.rep) ≃ₗ[k] surfaceBlock K g (A.map SimpleClass.rep) :=
  blockCongr k h (fun i : L => Iso.refl i.rep) g A

example (i j m : L) :
    markedBlock k 0 [.up i, .up j, .down m] ≃ₗ[k] (m.rep ⟶ i.rep ⊗ j.rep) :=
  sphereThree k (handle k C) i.rep j.rep m.rep

variable [BraidedCategory C] (r : RibbonStructure C)

example (hm : r.IsModular k) (D : k)
    (hD : D ^ 2 = ∑ i : L, ribbonSimpleDimensionOver k r i ^ 2) (i j m : L) :
    (fusionMultiplicity k i.rep j.rep m.rep : k) =
      ∑ a : L, surfaceS k r D (fusionUnitClass k) a ^ (-1 : ℤ) *
        (surfaceS k r D i a * (surfaceS k r D j a * surfaceS k r D (fusionDualClass k m) a)) := by
  rw [← sphereThree_finrank k (handle k C)]
  have h := marked_verlinde k r hm D hD 0 [.up i, .up j, .down m]
  norm_num [orientedClass] at h ⊢
  exact h

#print axioms wordMap_comp
#print axioms surfaceTensorMap_id
#print axioms surfaceTensorMap_comp
#print axioms blockMap_id
#print axioms blockMap_comp
#print axioms blockCongr
#print axioms orientedIso
#print axioms markedBlockEquiv
#print axioms marked_verlinde
