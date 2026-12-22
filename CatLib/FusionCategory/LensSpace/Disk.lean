/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:32:56 +08:00
-/
module

public import CatLib.FusionCategory.LensSpace.Induction

/-! # The disk skeleton of a lens space

Use the ball with its two boundary disks paired by one step around
their common polygon. The image of the disks has one region. The
equator gives one loop, whose incident sheets are the polygon sides.
The vertex link joins the last sheet to the first across the cut.
The loop is contracted with a resolution of its invariant tensor space.

See Turaev–Virelizier, arXiv:1006.3501, §§6.2–6.3, formula (9).
-/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The two half-edges carry dual invariant tensors. Allow redundant
resolutions, so choosing bases is unnecessary. -/
structure Resolution (S : C) where
  rank : ℕ
  incoming : Fin rank → (𝟙_ C ⟶ S)
  outgoing : Fin rank → (S ⟶ 𝟙_ C)
  duality (f : 𝟙_ C ⟶ S) : ∑ j, (f ≫ outgoing j) ≫ incoming j = f

variable [Fintype (SimpleClass C)]

def resolve (S : C) : Resolution S := by
  classical
  choose n a b e using fun _ : Unit => unitFamily_resolution ℂ S
  exact ⟨n (),a (),b (),(e ()).1⟩

abbrev sheets (V : C) (n : ℕ) := tensorPowerObject (Vᘁ : C) (n+1)

variable (p : PivotalStructure C) (V : C) (n : ℕ)
local notation "T" => (Vᘁ : C)
local notation "U" => tensorPowerObject (Vᘁ : C) n

def lastCut : sheets V n ≅ U ⊗ T :=
  (powerCut (T) n 1 (n+1) (by omega)).symm ≪≫ whiskerLeftIso (U) (ρ_ (T))

def firstCut : T ⊗ U ≅ sheets V n :=
  whiskerRightIso (ρ_ (T)).symm (U) ≪≫ powerCut (T) 1 n (n+1) rfl

/-- The link graph is a dipole with the ends of the n+1 parallel strands
offset by one. Its contraction bends the final strand across the cut. -/
def link (f : 𝟙_ C ⟶ sheets V n) (g : sheets V n ⟶ 𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C :=
  rotateLastForm p (f ≫ (lastCut V n).hom) ≫ (firstCut V n).hom ≫ g

def edge (R : Resolution (sheets V n)) : ℂ :=
  (TensorCategory.unitEndEquiv C ℂ).symm
    (End.of (∑ j, link p V n (R.incoming j) (R.outgoing j)))

omit [Fintype (SimpleClass C)] in
theorem edge_eq (R : Resolution (sheets V n)) : edge p V n R = moment p V (n+1) := by
  have h := wordRotation_frame_trace p V n (Iso.refl (sheets V n))
    (lastCut V n) (firstCut V n) (by ext; simp [lastCut]) (by ext; simp [firstCut])
    R.incoming R.outgoing R.duality
  apply (TensorCategory.unitEndEquiv C ℂ).injective
  rw [edge,AlgEquiv.apply_symm_apply]
  change _ = algebraMap ℂ (End (𝟙_ C)) _
  rw [Algebra.algebraMap_eq_smul_one]
  exact End.ext h

/-- Disk Euler characteristic one, one complementary ball. In degree
one use the sphere skeleton instead, since an edge of valence one
would be a boundary edge. -/
def disk (p : PivotalStructure C) (m : ℕ)
    (R : ∀ i : SimpleClass C, Resolution (sheets i.rep (m+1))) : ℂ :=
  (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * edge p i.rep (m+1) (R i)) / volume p

variable [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))] (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)

include ht in
theorem disk_surgery (hs : p.IsSpherical) (m : ℕ)
    (R : ∀ i : SimpleClass C, Resolution (sheets i.rep (m+1))) :
    disk p m R = numerator r (m+2) / volume p ^ 2 := by
  rw [disk,weighted_rotation p r ht hs]
  simp_rw [edge_eq]
  have nz : volume p ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  field_simp

end CatLib.LensSpace
