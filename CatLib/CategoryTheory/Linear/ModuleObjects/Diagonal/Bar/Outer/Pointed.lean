/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:38:17 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Outer.Invariant
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Classes


/-! # The kernel of the pointed map of invariant classes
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

/-- Pass from invariant cohomology to the pointed set of all twists. -/
def forgetClass : HId k H → Cohomology (groupComm k H) (le_refl 1) :=
  classMap j (bound k H) (groupComm k H) (by decide : 1 ≤ 2) (le_refl 1) ∘
    (groupEquiv (bound k H) (m := 1) (le_refl 2)).symm

variable {k H}

theorem forgetClass_mk (x : Z k H) :
    forgetClass k H (QuotientGroup.mk x) = Cosimplicial.classOf (groupComm k H) (le_refl 1)
      ⟨(j).app ⦋2⦌ x.val, map_cycle j x.property⟩ := rfl

theorem forgetClass_eq (x : Z k H) :
    forgetClass k H (QuotientGroup.mk x) = 1 ↔
      ∃ a : Hˣ, ambient k a = (j).app ⦋2⦌ x.val := by
  rw [eq_comm, forgetClass_mk, ← ambient_gauge]
  exact classOf_eq (groupComm k H) (le_refl 1) ⟨1,cycle_one A 2⟩ _

/-- Though the target is only a pointed set, the kernel is the image of
a group homomorphism. -/
theorem mem_range (z : HId k H) :
    z ∈ (toH k H).range ↔ forgetClass k H z = 1 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact (forgetClass_eq (invariant a)).mpr ⟨a.val, (embed_invariant a).symm⟩
  · induction z using QuotientGroup.induction_on with | _ x =>
    intro h
    obtain ⟨u,e⟩ := (forgetClass_eq x).mp h
    let a : lifts k H := ⟨u, (ambient_mem u).mp ⟨x.val,e.symm⟩⟩
    have p : invariant a = x := ext ((embed_invariant a).trans e)
    exact ⟨a,congrArg (QuotientGroup.mk (s := (boundary (bound k H) (m := 1) (le_refl 2)).range)) p⟩

variable (k H)

/-- The kernel comparison in invariant bar coordinates. -/
def barKernelEquiv : (toH k H).range ≃* (out k H).ker :=
  (QuotientGroup.quotientKerEquivRange (toH k H)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq same_kernel).trans
      ((QuotientGroup.quotientKerEquivRange (project k H)).trans
        (MulEquiv.subgroupCongr (project_range k H))))

theorem barKernelEquiv_apply (a : lifts k H) :
    (barKernelEquiv k H ⟨toH k H a, ⟨a,rfl⟩⟩).val = project k H a := by
  let φ := QuotientGroup.quotientKerEquivRange (toH k H)
  have e : φ (QuotientGroup.mk a) = ⟨toH k H a, ⟨a,rfl⟩⟩ := rfl
  rw [← e, barKernelEquiv, MulEquiv.trans_apply]
  rw [show (QuotientGroup.quotientKerEquivRange (toH k H)).symm (φ (QuotientGroup.mk a)) =
    QuotientGroup.mk a from φ.symm_apply_apply _]
  rfl

end CatLib.ModuleObjects.Diagonal.Bar.Outer
