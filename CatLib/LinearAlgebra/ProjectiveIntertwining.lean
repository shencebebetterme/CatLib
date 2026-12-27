/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:13:37 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Recovering a projective transformation from its action on operators
-/

@[expose] public section
noncomputable section
namespace Matrix.ProjGenLinGroup
open scoped MatrixGroups

variable {K n B : Type*} [CommRing K] [Fintype n] [DecidableEq n]
    [Ring B] [Algebra K B] (e : Matrix n n K ≃ₐ[K] B)

/-- Conjugation through a chosen matrix algebra presentation. -/
def linearAction : GL n K →* (B ≃ₐ[K] B) where
  toFun g :=
    { toFun := fun x => e g.val * x * e (g⁻¹).val
      invFun := fun x => e (g⁻¹).val * x * e g.val
      left_inv := fun x => by
        simp only [mul_assoc]
        rw [← mul_assoc (e (g⁻¹).val) (e g.val),← map_mul,Units.inv_mul,map_one,one_mul,
          mul_one]
      right_inv := fun x => by
        simp only [mul_assoc]
        rw [← mul_assoc (e g.val) (e (g⁻¹).val),← map_mul,Units.mul_inv,map_one,one_mul,
          mul_one]
      map_add' := fun x y => by rw [mul_add,add_mul]
      map_mul' := fun x y => by
        simp only [mul_assoc]
        rw [← mul_assoc (e (g⁻¹).val) (e g.val),← map_mul,Units.inv_mul,map_one,one_mul]
      commutes' := fun k => by
        rw [← Algebra.commutes,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one] }
  map_one' := by ext x; change e (1 : GL n K).val * x * e ((1 : GL n K)⁻¹).val = x; simp
  map_mul' := by
    intro g h
    apply AlgEquiv.ext
    intro x
    change e (g*h).val * x * e ((g*h)⁻¹).val = e g.val * (e h.val * x * e (h⁻¹).val) * e (g⁻¹).val
    simp [mul_assoc]

/-- A projective transformation acts on the full matrix algebra,
read through any chosen algebra isomorphism. -/
def onOperators : PGL(n,K) →* (B ≃ₐ[K] B) :=
  lift (linearAction e) (by
    apply MonoidHom.ext
    intro a
    apply AlgEquiv.ext
    intro x
    change e (GeneralLinearGroup.scalar n a).val * x * e ((GeneralLinearGroup.scalar n a)⁻¹).val = x
    have he : e (GeneralLinearGroup.scalar n a).val = algebraMap K B a := e.commutes _
    rw [he,Algebra.commutes,mul_assoc,← he,← map_mul,Units.mul_inv,map_one,mul_one])

theorem onOperators_mk_iff (g : GL n K) (x y : B) :
    onOperators e (mk g) x = y ↔ e g.val * x = y * e g.val := by
  rw [onOperators,lift_mk]
  change e g.val * x * e (g⁻¹).val = y ↔ _
  constructor
  · rintro rfl
    rw [mul_assoc _ (e (g⁻¹).val),← map_mul,Units.inv_mul,map_one,mul_one]
  · intro h
    rw [h,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]

/-- The intertwining equation may equivalently be checked on every lift. -/
theorem onOperators_iff (g : PGL(n,K)) (x y : B) :
    onOperators e g x = y ↔ ∀ T : GL n K, g = mk T → e T.val * x = y * e T.val := by
  constructor
  · rintro h T rfl
    exact (onOperators_mk_iff e T x y).mp h
  · obtain ⟨T,rfl⟩ := mk_surjective g
    exact fun h => (onOperators_mk_iff e T x y).mpr (h T rfl)

theorem onOperators_injective : Function.Injective (onOperators e) := by
  intro g h he
  have hm : onOperators e (g⁻¹*h) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  apply inv_mul_eq_one.mp
  obtain ⟨U,hU⟩ := mk_surjective (g⁻¹*h)
  rw [← hU] at hm ⊢
  rw [mk_eq_one,Subgroup.mem_center_iff]
  intro V
  apply Units.ext
  apply e.injective
  rw [Units.val_mul,Units.val_mul,map_mul,map_mul,eq_comm,← onOperators_mk_iff,hm]
  rfl

/-- A generating family of operators determines the projective class. -/
theorem eq_of_onOperators {s : Set B} (hs : Algebra.adjoin K s = ⊤)
    {g h : PGL(n,K)} (he : ∀ x ∈ s, onOperators e g x = onOperators e h x) : g = h := by
  apply onOperators_injective e
  have ht : (onOperators e g).toAlgHom = (onOperators e h).toAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs (fun x hx => he x hx)
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun ht x)

section Transport
variable {L : Type*} [CommRing L]
local notation "A" k => onOperators (AlgEquiv.refl : Matrix n n k ≃ₐ[k] Matrix n n k)

/-- Coefficient change transports the conjugation action with no choice
of scalar representatives. -/
theorem onOperators_map (σ : K →+* L) (g : PGL(n,K)) (x : Matrix n n K) :
    (A L) (map σ g) (σ.mapMatrix x) = σ.mapMatrix ((A K) g x) := by
  obtain ⟨g,rfl⟩ := mk_surjective g
  rw [map_mk,onOperators_mk_iff]
  have he : g.val * x = (A K) (mk g) x * g.val :=
    (onOperators_mk_iff (AlgEquiv.refl : Matrix n n K ≃ₐ[K] Matrix n n K) g x _).mp rfl
  simpa only [map_mul] using! congrArg σ.mapMatrix he

theorem onOperators_map_iff (σ : K ≃+* L) (g : PGL(n,L)) (x y : Matrix n n K) :
    (A K) (map σ.symm.toRingHom g) x = y ↔
      (A L) g (σ.mapMatrix x) = σ.mapMatrix y := by
  rw [← (σ.mapMatrix (m := n)).injective.eq_iff]
  change σ.toRingHom.mapMatrix ((A K) (map σ.symm.toRingHom g) x) = _ ↔ _
  rw [← onOperators_map,← MonoidHom.comp_apply (map σ.toRingHom),← map_comp,
    show σ.toRingHom.comp σ.symm.toRingHom = RingHom.id L by ext; simp,
    map_id,MonoidHom.id_apply]
  rfl
end Transport

end Matrix.ProjGenLinGroup
