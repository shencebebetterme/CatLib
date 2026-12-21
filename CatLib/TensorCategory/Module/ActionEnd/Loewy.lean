/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:42:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Jacobson
public import CatLib.TensorCategory.Module.ActionEnd.Idempotent

/-! # Loewy truncations as topologizing reflectors -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

def power (M : Type*) [Category* M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M] :
    ℕ → M ⥤ M
  | 0 => 𝟭 M
  | n+1 => rad k M ⋙ power M n

instance power_mono (n : ℕ) : (power k M n).PreservesMonomorphisms := by
  induction n with
  | zero => rw [power]; infer_instance
  | succ n ih => rw [power]; infer_instance

instance power_epi (n : ℕ) : (power k M n).PreservesEpimorphisms := by
  induction n with
  | zero => rw [power]; infer_instance
  | succ n ih => rw [power]; infer_instance

def inclusion : ∀ (n : ℕ) (X : M), (power k M n).obj X ⟶ X
  | 0,X => 𝟙 X
  | n+1,X => inclusion n ((rad k M).obj X) ≫ inc k X

instance (n : ℕ) (X : M) : Mono (inclusion k n X) := by
  induction n generalizing X with
  | zero => exact inferInstanceAs (Mono (𝟙 X))
  | succ n ih =>
    let := ih ((rad k M).obj X)
    exact inferInstanceAs (Mono (inclusion k n ((rad k M).obj X) ≫ inc k X))

@[reassoc] theorem inclusion_natural (n : ℕ) {X Y : M} (f : X ⟶ Y) :
    (power k M n).map f ≫ inclusion k n Y = inclusion k n X ≫ f := by
  induction n generalizing X Y with
  | zero => change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp
  | succ n ih =>
    change (power k M n).map ((rad k M).map f) ≫ inclusion k n _ ≫ inc k Y =
      (inclusion k n _ ≫ inc k X) ≫ f
    rw [← assoc,ih,assoc,natural,assoc]

/-- The objects of Loewy length at most n. -/
def stage (n : ℕ) : ObjectProperty M := fun X => IsZero ((power k M n).obj X)

theorem stage_one (X : M) : stage k 1 X ↔ IsFiniteSemisimple X := zero_iff k X

theorem stage_iff (n : ℕ) (X : M) : stage k n X ↔ inclusion k n X = 0 :=
  ⟨fun h => IsZero.eq_zero_of_src h _,IsZero.of_mono_eq_zero _⟩

theorem monotone : Monotone (stage k (M := M)) := by
  apply monotone_nat_of_le_succ
  intro n X h
  have p := (power k M n).map_mono (inc k X)
  exact IsZero.of_mono_eq_zero _ (IsZero.eq_zero_of_tgt h ((power k M n).map (inc k X)))

variable (n : ℕ)
instance : (stage k (M := M) n).IsClosedUnderSubobjects where
  prop_of_mono f _ h :=
    IsZero.of_mono_eq_zero _ (IsZero.eq_zero_of_tgt h ((power k M n).map f))

instance : (stage k (M := M) n).IsClosedUnderQuotients where
  prop_of_epi f _ h :=
    IsZero.of_epi_eq_zero _ (IsZero.eq_zero_of_src h ((power k M n).map f))

instance : (stage k (M := M) n).ContainsZero where
  exists_zero := ⟨0,isZero_zero M,(stage_iff k _ _).mpr ((isZero_zero M).eq_zero_of_tgt _)⟩

instance : (stage k (M := M) n).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨G,hG⟩
    rw [stage_iff]
    apply limit.hom_ext
    intro i
    rw [← inclusion_natural,(stage_iff k _ _).mp (hG i),comp_zero,zero_comp]

theorem quotient_iff {X Y : M} (q : X ⟶ Y) [Epi q] :
    stage k n Y ↔ inclusion k n X ≫ q = 0 := by
  rw [stage_iff,← inclusion_natural,comp_eq_zero_iff_of_epi]

local notation "L" => stage k (M := M) n

/-- The pointwise radical power is precisely the kernel of the unit
of the reflector, independent of any right exactness of rad. -/
theorem kernel_cap (X : M) :
    Subobject.mk (inclusion k n X) = kernelSubobject ((quotient k L).hom.app X) := by
  let q : X ⟶ (tau k L).obj.obj X := (quotient k L).hom.app X
  have e : inclusion k n X ≫ q = 0 := (quotient_iff k n q).mp (tau_mem k L X)
  change _ = Subobject.mk (kernel.ι q)
  apply le_antisymm
  · exact Subobject.mk_le_mk_of_comm (kernel.lift q _ e) (kernel.lift_ι _ _ _)
  have c := (quotient_iff k n (cokernel.π (inclusion k n X))).mpr (cokernel.condition _)
  obtain ⟨g,hg⟩ := factors k L c (cokernel.π (inclusion k n X))
  have u : kernel.ι q ≫ cokernel.π (inclusion k n X) = 0 := by
    rw [← hg]
    exact (kernel.condition_assoc q g).trans (zero_comp ..)
  exact Subobject.mk_le_mk_of_comm (Abelian.monoLift _ _ u) (Abelian.monoLift_comp _ _ _)

end CatLib.Loewy
