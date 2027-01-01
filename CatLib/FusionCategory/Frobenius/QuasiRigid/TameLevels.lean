/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:17:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.TameShift
public import CatLib.FusionCategory.Frobenius.GeometricDetectors
public import CatLib.FusionCategory.Frobenius.PowerLifting

/-! # Power quotients of the tame geometric group
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.OpenChart
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open NormalExtension
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
    {D : MvPolynomial J k} {C : Constants P k} {p m e : ℕ}

open Specialization Specialization.Images

variable {X : OpenChart C D} {H : Subgroup P.G}

theorem power_projection (X : OpenChart C D) (labels : ∀ b : P.G, b^e ∈ H)
    (pos : 0 < e) (hm : 0 < m) (he : p.Coprime e) (cop : p.Coprime m) :
    ∃ f : X.tameGroup p →* X.quotient H m, Continuous f ∧ Surjective f ∧
      ∀ x, f (X.tameMap p x) = X.s H m x := by
  have kill : ∀ x ∈ X.loops ⊤, Primary p x → X.s H m x = 1 := by
    rintro x ⟨b,h,_,e₀⟩ a
    have v : x^e ∈ X.loops H :=
      ⟨b^e,curve_pow h e,labels b,by rw [map_pow,e₀,map_pow]⟩
    exact prime_power_trivial (X.s H m) (X.continuous_s H m) ((primary_iff _).mp a)
      (Nat.mul_pos pos hm) (he.mul_right cop) (by rw [← map_pow,pow_mul]; exact X.kills _ _ _ v)
  obtain ⟨f,c,u⟩ := factor_tame (X := X) (X.continuous_s H m) kill
  exact ⟨f,c,fun y => by
    obtain ⟨x,rfl⟩ := X.onto_s H m y
    exact ⟨_,u x⟩,u⟩

/-- The arithmetic presentation used by the lifting theorem. -/
def tameFinite (X : OpenChart C D) (N : OpenNormalSubgroup (X.tameGroup p)) :
    C.degree.ker →* Images.Part N :=
  (Images.project N).comp ((X.tameMap p).comp (Detectors.geometric X))

theorem tame_bounded (X : OpenChart C D) (N : OpenNormalSubgroup (X.tameGroup p))
    (kill : ∀ x ∈ X.loops ⊤, Images.project N (X.tameMap p x) ^ m = 1) :
    Detectors.Bounded D H m (X.tameFinite N) := by
  have c : Continuous (Detectors.geometric X) :=
    (X.cont.comp continuous_subtype_val).subtype_mk _
  have u := (X.tame_continuous p).comp c
  refine ⟨(projects N).comp ((X.tame_onto p).comp (Detectors.surj X)),?_,?_,?_⟩
  · have e : ((X.tameFinite N).ker : Set C.degree.ker) =
        (X.tameMap p ∘ Detectors.geometric X) ⁻¹' N := by
      ext
      exact QuotientGroup.eq_one_iff _
    rw [e]
    exact N.isOpen.preimage u
  · intro g mg
    have e : Detectors.geometric X g = 1 := Subtype.ext (X.unramified _ mg)
    rw [tameFinite,MonoidHom.comp_apply,MonoidHom.comp_apply,e,map_one,map_one]
  exact fun g m _ => kill _ ⟨g.val,m,Subgroup.mem_top _,rfl⟩

end CatLib.Frobenius.External.Companion.Affine.OpenChart
