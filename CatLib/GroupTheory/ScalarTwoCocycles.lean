/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:26:37 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TwistedTwo
public import CatLib.GroupTheory.AssociatorCoboundary

/-! # Scalar two-cocycles, changes of basis and second cohomology -/

@[expose] public section
noncomputable section
namespace CatLib
universe u
variable (G A : Type u) [Group G] [CommGroup A]

/-- Multiplicative two-cocycles, with no unit normalization imposed. -/
def scalarCocycles : Subgroup (G → G → A) where
  carrier := {j | IsTwistedTwoCocycle (1 : G →* MulAut A) j}
  one_mem' := by intro a b c; rfl
  mul_mem' := by
    intro j l hj hl a b c
    change j _ _ * l _ _ * (j _ _ * l _ _) = j _ _ * l _ _ * (j _ _ * l _ _)
    rw [mul_mul_mul_comm,hj a b c,hl a b c,mul_mul_mul_comm]
    rfl
  inv_mem' := by
    intro j hj a b c
    change (j _ _)⁻¹ * (j _ _)⁻¹ = (j _ _)⁻¹ * (j _ _)⁻¹
    rw [← mul_inv,hj a b c,mul_inv]
    rfl

abbrev ScalarH2 := Multiplicative (groupCohomology (twistedCoefficients (1 : G →* MulAut A)) 2)

namespace ScalarCocycle

variable {G A}

theorem mem_iff {j : G → G → A} : j ∈ scalarCocycles G A ↔
    IsAssociatorGauge (fun _ _ _ => 1) (fun _ _ _ => 1) j := by
  change (∀ a b c, j (a*b) c * j a b = j b c * j a (b*c)) ↔ _
  simp only [IsAssociatorGauge,one_mul,associatorCoboundary,eq_comm (a := (1 : A)),div_eq_one]
  exact ⟨fun h a b c => (h a b c).symm,fun h a b c => (h a b c).symm⟩

theorem law (j : scalarCocycles G A) : IsTwistedTwoCocycle (1 : G →* MulAut A) j.val :=
  j.property

def classes (G A : Type u) [Group G] [CommGroup A] : scalarCocycles G A →* ScalarH2 G A :=
  MonoidHom.mk' (fun j => Multiplicative.ofAdd (law j).cohomologyClass)
    fun j l => congrArg Multiplicative.ofAdd
      ((law j).cohomologyClass_mul (law l) (law (j*l)) rfl)

theorem classes_surjective : Function.Surjective (classes G A) := by
  intro c
  obtain ⟨j,h,e⟩ := exists_twistedTwoCocycle_of_class (1 : G →* MulAut A) c.toAdd
  exact ⟨⟨j,h⟩,congrArg Multiplicative.ofAdd e⟩

theorem classes_eq_iff (j l : scalarCocycles G A) :
    classes G A j = classes G A l ↔
      ∃ s : G → A, ∀ a b, j.val a b * s (a*b) = l.val a b * (s a * s b) := by
  change Multiplicative.ofAdd (law j).cohomologyClass = Multiplicative.ofAdd (law l).cohomologyClass ↔ _
  rw [Equiv.apply_eq_iff_eq,(law j).cohomologyClass_eq_iff (law l)]
  exact exists_congr fun s => forall_congr' fun a => forall_congr' fun b => by
    change _ * _ = _ * (s b * s a) ↔ _
    rw [mul_comm (s b)]

theorem classes_one_iff (j : scalarCocycles G A) :
    classes G A j = 1 ↔ ∃ s : G → A, ∀ a b, j.val a b * s (a*b) = s a * s b := by
  rw [← map_one (classes G A),classes_eq_iff]
  simp

def pull (p : MulAut G) (j : scalarCocycles G A) : scalarCocycles G A :=
  ⟨fun a b => j.val (p a) (p b), by
    intro a b c
    change j.val (p (a*b)) (p c) * j.val (p a) (p b) =
      j.val (p b) (p c) * j.val (p a) (p (b*c))
    rw [map_mul,map_mul]
    exact law j _ _ _⟩

end ScalarCocycle
end CatLib
