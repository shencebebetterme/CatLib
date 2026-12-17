/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:59:01 +08:00
-/
module

public import CatLib.AlgebraicGeometry.CommonDensePoint
public import CatLib.AlgebraicGeometry.CharacterGluing

/-! # Lifting characters by translations

For two finite type algebras, the images of two maps with the same
nilpotent preimages have a common rational point. When translations
in the smaller algebra commute with translations from the larger one,
this common point gives a lift of an arbitrary character.

The ambient algebra need only be commutative modulo a nil ideal.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine

variable {k A D : Type*} [Field k] [Ring A] [CommRing D] [Algebra k A] [Algebra k D]
  (q : A →ₐ[k] D) (B : Subalgebra k A)

/-- Restrict a quotient to the image of a subalgebra. -/
def projection : B →ₐ[k] B.map q :=
  (q.comp B.val).codRestrict _ fun a => ⟨a.val,a.property,rfl⟩

theorem projection_surjective : Function.Surjective (projection q B) := by
  rintro ⟨_,a,ha,rfl⟩
  exact ⟨⟨a,ha⟩,rfl⟩

theorem finiteType_map [Algebra.FiniteType k B] : Algebra.FiniteType k (B.map q) :=
  Algebra.FiniteType.of_surjective _ (projection_surjective q B)

/-- Characters annihilate nil ideals. -/
theorem factor_character (nil : ∀ a, q a = 0 → IsNilpotent a) (x : B →ₐ[k] k) :
    ∃ y : B.map q →ₐ[k] k, y.comp (projection q B) = x := by
  let p := projection q B
  have h : RingHom.ker p.toRingHom ≤ RingHom.ker x.toRingHom := by
    intro a ha
    have e : q a.val = 0 := congrArg Subtype.val (show p a = 0 from ha)
    have n : IsNilpotent a := (IsNilpotent.map_iff (f := B.val) Subtype.val_injective).mp
      (nil a.val e)
    exact isNilpotent_iff_eq_zero.mp (n.map x)
  let y := RingHom.liftOfSurjective p.toRingHom (projection_surjective q B)
    ⟨x.toRingHom,h⟩
  have e (a : B) : y (p a) = x a :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have scalar (r : k) : y (algebraMap k (B.map q) r) = r := by
    rw [← p.commutes, e, x.commutes]
    rfl
  exact ⟨{ y with commutes' := scalar }, AlgHom.ext e⟩

variable [IsAlgClosed k] [Nontrivial D]

include q in
theorem exists_character_of_finite [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  have := finiteType_map q B
  obtain ⟨p⟩ := exists_point k (B.map q)
  exact ⟨p.comp (projection q B)⟩

/-- Translate a common rational point to the prescribed character. -/
theorem lift_character (nil : ∀ a, q a = 0 → IsNilpotent a)
    {B T : Subalgebra k A} [Algebra.FiniteType k B] [Algebra.FiniteType k T]
    (i : B ≤ T) (x : B →ₐ[k] k) (L : B ≃ₐ[k] B)
    (translate : ∀ y : T →ₐ[k] k, ∃ (R : T ≃ₐ[k] T) (r : B ≃ₐ[k] B),
      (∀ a, R (Subalgebra.inclusion i a) = Subalgebra.inclusion i (r a)) ∧
      (∀ a, y (Subalgebra.inclusion i (L a)) = x (r a))) :
    ∃ z : T →ₐ[k] k, z.comp (Subalgebra.inclusion i) = x := by
  have := finiteType_map q T
  let f := (projection q T).comp (Subalgebra.inclusion i)
  have iff_nil (a : B) : IsNilpotent (f a) ↔ IsNilpotent a := by
    refine ⟨?_, fun h => h.map f⟩
    rintro ⟨n,hn⟩
    have e : q (a.val ^ n) = 0 := by
      rw [map_pow]
      exact congrArg Subtype.val hn
    obtain ⟨m,hm⟩ := nil _ e
    exact ⟨n*m,Subtype.ext (by rw [pow_mul]; exact hm)⟩
  obtain ⟨u,v,huv⟩ := common_point_of_same_nilpotents f (f.comp L.toAlgHom)
    (fun a => (iff_nil a).trans
      ((IsNilpotent.map_iff L.injective).symm.trans (iff_nil (L a)).symm))
  obtain ⟨R,r,hr,hx⟩ := translate (v.comp (projection q T))
  refine ⟨(u.comp (projection q T)).comp R.symm.toAlgHom, AlgHom.ext fun a => ?_⟩
  obtain ⟨b,rfl⟩ := r.surjective a
  change u (projection q T (R.symm (Subalgebra.inclusion i (r b)))) = _
  rw [← hr, R.symm_apply_apply]
  exact (DFunLike.congr_fun huv b).trans (hx b)

/-- A compatible family of finite stages descends through the nil
quotient. This permits gluing characters over arbitrary index types. -/
theorem character_of_stages (surj : Function.Surjective q)
    (nil : ∀ a, q a = 0 → IsNilpotent a) {ι : Type*} [Nonempty ι]
    (S : Finset ι → Subalgebra k A) (mono : Monotone S)
    (generate : ∀ s D, s.Nonempty → (∀ i ∈ s, S {i} ≤ D) → S s ≤ D)
    (cover : ∀ a, ∃ s, a ∈ S s) (finite : ∀ s, Algebra.FiniteType k (S s))
    (extend : ∀ {s t} (h : s ⊆ t) (x : S s →ₐ[k] k),
      ∃ y : S t →ₐ[k] k, y.comp (Subalgebra.inclusion (mono h)) = x) :
    Nonempty (A →ₐ[k] k) := by
  let C : CharacterCover k D ι := {
    stage := fun s => (S s).map q
    mono := fun _ _ h => Subalgebra.map_mono (mono h)
    generate := by
      intro s E hs h x hx
      obtain ⟨a,ha,rfl⟩ := hx
      exact generate s (E.comap q) hs (fun i hi y hy => h i hi ⟨y,hy,rfl⟩) ha
    cover := by
      intro x
      obtain ⟨a,rfl⟩ := surj x
      obtain ⟨s,ha⟩ := cover a
      exact ⟨s,a,ha,rfl⟩
    finite := by
      intro i
      have := finite {i}
      exact finiteType_map q (S {i})
    extend := by
      intro s t h x
      obtain ⟨y,e⟩ := extend h (x.comp (projection q (S s)))
      obtain ⟨z,hz⟩ := factor_character q (S t) nil y
      refine ⟨z,AlgHom.ext fun a => ?_⟩
      obtain ⟨b,rfl⟩ := projection_surjective q (S s) a
      exact (DFunLike.congr_fun hz (Subalgebra.inclusion (mono h) b)).trans
        (DFunLike.congr_fun e b)
  }
  obtain ⟨x⟩ := C.exists_character
  exact ⟨x.comp q⟩

end CatLib.Affine
