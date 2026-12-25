/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:37:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Outer.Ambient


/-! # Invariant cocycles and the homomorphism from conjugating units
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Outer
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "ι" => BialgHom.id k H
local notation "A" => units (algebra k H)
local notation "B" => units (invariants (BialgHom.id k H))
local notation "j" => embed (BialgHom.id k H)

variable (k H)

theorem bound : GroupCommutativeTo 2 B := CommutativeTo.units (commutative_id k H)

abbrev Z := cycles (bound k H) (m := 2) (le_refl 2)

abbrev HId := CohomologyGroup (bound k H) (m := 1) (le_refl 2)

variable {k H}

/-- An inner bialgebra automorphism produces an invariant two-cocycle. -/
def invariant (a : lifts k H) : Z k H :=
  let t := (ambient_mem a.val).mpr a.property
  ⟨t.choose, (map_cycle_iff j (embed_injective ι 3) t.choose).mp
    (t.choose_spec.symm ▸ ambient_cycle a.val)⟩

theorem embed_invariant (a : lifts k H) :
    (j).app ⦋2⦌ (invariant a).val = ambient k a.val :=
  ((ambient_mem a.val).mpr a.property).choose_spec

theorem ext {x y : Z k H} (e : (j).app ⦋2⦌ x.val = (j).app ⦋2⦌ y.val) : x = y :=
  Subtype.ext (embed_injective ι 2 e)

variable (k H)

def cocycle : lifts k H →* Z k H where
  toFun := invariant
  map_one' := by
    apply ext
    rw [embed_invariant]
    change binaryUnit k H (defect k 1) = (j).app ⦋2⦌ 1
    rw [defect, map_one, map_one, inv_one, one_mul, map_one, map_one]
  map_mul' a b := by
    apply ext
    change _ = (j).app ⦋2⦌ ((invariant a).val * (invariant b).val)
    rw [embed_invariant, map_mul, embed_invariant, embed_invariant]
    exact (congrArg (binaryUnit k H) (defect_mul a.val b.val b.property)).trans (map_mul _ _ _)

/-- Pass to invariant cohomology. -/
def toH : lifts k H →* HId k H :=
  (QuotientGroup.mk' (boundary (bound k H) (m := 1) (le_refl 2)).range).comp (cocycle k H)

variable {k H}

/-- On forgetting invariance, a boundary from a central unit has the same
formula as the cocycle of a conjugation. -/
theorem embed_boundary (x : (B).obj ⦋1⦌) {a : Hˣ}
    (h : (j).app ⦋1⦌ x = unaryUnit k H a) :
    (j).app ⦋2⦌ (boundary (bound k H) (le_refl 2) x).val = ambient k a := by
  rw [boundary_apply, map_mul, map_inv, map_product, map_product, h, ambient_eq]

theorem same_kernel : (toH k H).ker = (project k H).ker := by
  apply Subgroup.ext
  intro a
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, project_eq_one]
  change (QuotientGroup.mk (invariant a) : HId k H) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨c,hc⟩ := (unaryUnit k H).surjective ((j).app ⦋1⦌ t)
    refine ⟨c, (unary_mem (k := k) c).mp ⟨t,hc.symm⟩, (binaryUnit k H).injective ?_⟩
    change ambient k a.val = ambient k c
    rw [← embed_invariant, ← h, embed_boundary t hc.symm]
  · rintro ⟨c,hc,p⟩
    obtain ⟨t,ht⟩ := (unary_mem (k := k) c).mpr hc
    refine ⟨t, ext ?_⟩
    rw [embed_boundary t ht, embed_invariant]
    exact congrArg (binaryUnit k H) p.symm

end CatLib.ModuleObjects.Diagonal.Bar.Outer
