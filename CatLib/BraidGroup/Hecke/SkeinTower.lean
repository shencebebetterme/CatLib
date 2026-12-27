/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Homfly/SkeinTower, Lemmas/Homfly/SkeinLimit.
-/
module

public import CatLib.BraidGroup.Hecke.Skein
public import CatLib.BraidGroup.Hecke.TowerInjective
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # The HOMFLY skein tower and the standard Hecke normalization -/

namespace DirectLimit.Algebra

variable {R : Type*} [CommSemiring R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {G G' : ι → Type*} [∀ i, Semiring (G i)] [∀ i, Algebra R (G i)] [∀ i, Semiring (G' i)]
  [∀ i, Algebra R (G' i)] (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) (f' : ∀ i j, i ≤ j → G' i →ₐ[R] G' j)
  [DirectedSystem G (fun _ _ h => ⇑(f _ _ h))] [DirectedSystem G' (fun _ _ h => ⇑(f' _ _ h))]

/-- Two directed systems of algebras that are isomorphic stage by stage, compatibly with the
transition maps, have isomorphic direct limits. -/
noncomputable def equivOfEquiv (e : ∀ i, G i ≃ₐ[R] G' i)
    (he : ∀ i j (h : i ≤ j) (x : G i), e j (f i j h x) = f' i j h (e i x)) :
    DirectLimit G (fun _ _ h => f _ _ h) ≃ₐ[R] DirectLimit G' (fun _ _ h => f' _ _ h) :=
  AlgEquiv.ofAlgHom
    (DirectLimit.Algebra.lift G (fun _ _ h => f _ _ h) _
      (fun i => (DirectLimit.Algebra.of G' (fun _ _ h => f' _ _ h) i).comp (e i).toAlgHom)
      (fun i j h x => by
        change DirectLimit.Algebra.of G' (fun _ _ h => f' _ _ h) j (e j (f i j h x)) =
          DirectLimit.Algebra.of G' (fun _ _ h => f' _ _ h) i (e i x)
        rw [he]
        exact DirectLimit.Algebra.of_f h (e i x)))
    (DirectLimit.Algebra.lift G' (fun _ _ h => f' _ _ h) _
      (fun i => (DirectLimit.Algebra.of G (fun _ _ h => f _ _ h) i).comp (e i).symm.toAlgHom)
      (fun i j h x => by
        change DirectLimit.Algebra.of G (fun _ _ h => f _ _ h) j ((e j).symm (f' i j h x)) =
          DirectLimit.Algebra.of G (fun _ _ h => f _ _ h) i ((e i).symm x)
        have h1 : (e j).symm (f' i j h x) = f i j h ((e i).symm x) := by
          rw [AlgEquiv.symm_apply_eq, he, AlgEquiv.apply_symm_apply]
        rw [h1]
        exact DirectLimit.Algebra.of_f h ((e i).symm x)))
    (by
      apply DirectLimit.Algebra.hom_ext
      intro i
      ext x
      simp)
    (by
      apply DirectLimit.Algebra.hom_ext
      intro i
      ext x
      simp)

end DirectLimit.Algebra

namespace CatLib.Homfly

open ArtinBraid

namespace SkeinAlgebra

variable {K : Type*} [Field K] (t x : K) {m n : ℕ}

/-- Agreement on crossing generators suffices to test equality of algebra maps. -/
theorem ext_generator {A : Type*} [Ring A] [Algebra K A]
    {f g : SkeinAlgebra K t x n →ₐ[K] A}
    (h : ∀ i, f (ofBraid t x (generator n i)) = g (ofBraid t x (generator n i))) :
    f = g := by
  have he : (f.toMonoidHom.comp (ofBraid t x)).toHomUnits =
      (g.toMonoidHom.comp (ofBraid t x)).toHomUnits :=
    GroupOn.hom_ext fun i => Units.ext (h i)
  exact algHom_ext t x fun β => congrArg Units.val (DFunLike.congr_fun he β)

private theorem insert_zero_generator (h : m ≤ n) (i : Fin (m - 1)) :
    ArtinBraid.insert n 0 m (generator m i) =
      generator n (Fin.castLE (Nat.sub_le_sub_right h 1) i) := by
  rw [insert_generator (by omega), zero_add, ← adjacent_eq]
  rfl

/-- Add straight strands using the existing insertion of Artin braids. -/
noncomputable def incl (h : m ≤ n) : SkeinAlgebra K t x m →ₐ[K] SkeinAlgebra K t x n :=
  lift t x ((ofBraid t x).comp (ArtinBraid.insert n 0 m)) fun i => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv, insert_zero_generator h]
    exact ofBraid_skein t x _

@[simp] theorem incl_ofBraid (h : m ≤ n) (β : GroupOn m) :
    incl t x h (ofBraid t x β) = ofBraid t x (ArtinBraid.insert n 0 m β) :=
  lift_ofBraid ..

theorem incl_generator (h : m ≤ n) (i : Fin (m - 1)) :
    incl t x h (ofBraid t x (generator m i)) =
      ofBraid t x (generator n (Fin.castLE (Nat.sub_le_sub_right h 1) i)) := by
  rw [incl_ofBraid, insert_zero_generator h]

instance instDirectedSystem :
    DirectedSystem (SkeinAlgebra K t x) (fun _ _ h => ⇑(incl t x h)) where
  map_self n y := by
    have he : incl t x (le_refl n) = AlgHom.id K _ :=
      ext_generator t x fun i => by rw [incl_generator]; rfl
    rw [he]
    rfl
  map_map k j i hij hjk y := by
    have he : (incl t x hjk).comp (incl t x hij) = incl t x (hij.trans hjk) :=
      ext_generator t x fun i => by
        rw [AlgHom.comp_apply, incl_generator, incl_generator, incl_generator]
        rfl
    exact DFunLike.congr_fun he y

/-- The inverse of the skein presentation sends crossings to Hecke generators. -/
theorem heckeEquiv_symm_generator (ht : t ≠ 0) (i : Fin (n - 1)) :
    (heckeEquiv t x ht n).symm (ofBraid t x (generator n i)) =
      HeckeAlgebra.T (x * t⁻¹) (t⁻¹ * t⁻¹) i := by
  apply (heckeEquiv t x ht n).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (HeckeAlgebra.liftBraid_T ..).symm

theorem heckeEquiv_symm_incl (ht : t ≠ 0) (h : m ≤ n) (y : SkeinAlgebra K t x m) :
    (heckeEquiv t x ht n).symm (incl t x h y) =
      HeckeAlgebra.incl _ _ h ((heckeEquiv t x ht m).symm y) := by
  have he : (heckeEquiv t x ht n).symm.toAlgHom.comp (incl t x h) =
      (HeckeAlgebra.incl _ _ h).comp (heckeEquiv t x ht m).symm.toAlgHom :=
    ext_generator t x fun i => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, incl_generator,
        heckeEquiv_symm_generator, HeckeAlgebra.incl_T]
  exact DFunLike.congr_fun he y

theorem incl_injective (ht : t ≠ 0) (h : m ≤ n) : Function.Injective (incl t x h) := by
  intro y z hy
  apply (heckeEquiv t x ht m).symm.injective
  apply HeckeAlgebra.incl_injective _ _ h
  rw [← heckeEquiv_symm_incl, ← heckeEquiv_symm_incl, hy]

theorem finrank_eq_factorial (ht : t ≠ 0) (n : ℕ) :
    Module.finrank K (SkeinAlgebra K t x n) = n.factorial :=
  (heckeEquiv t x ht n).symm.toLinearEquiv.finrank_eq.trans
    (HeckeAlgebra.finrank_eq_factorial K _ _ n)

end SkeinAlgebra

/-- The inductive limit of the tower of skein algebras along the maps
`CatLib.Homfly.SkeinAlgebra.incl` that add strands, as Mathlib's direct limit of a directed system of
algebras; it is a ring and a `K`-algebra.  The tower is indexed from `k = 0` strands; the
algebras on zero and on one strand are both the ground field. -/
abbrev SkeinLimit (K : Type*) [Field K] (t x : K) : Type _ :=
  DirectLimit (SkeinAlgebra K t x) (fun _ _ h => SkeinAlgebra.incl t x h)

namespace SkeinAlgebra

variable {K : Type*} [Field K] (t x : K)

/-- The canonical algebra map from the skein algebra on `n` strands to the inductive limit of
the tower. -/
noncomputable def toSkeinLimit (n : ℕ) : SkeinAlgebra K t x n →ₐ[K] SkeinLimit K t x :=
  DirectLimit.Algebra.of (SkeinAlgebra K t x) (fun _ _ h => incl t x h) n

variable {t x} {a b : K}

/-- A family of isomorphisms from the skein algebras onto the Hecke algebras that commutes with
the tower maps induces an isomorphism from the limit of the skein tower onto the limit of the
Hecke tower. -/
noncomputable def limitEquiv (φ : ∀ k : ℕ, SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebra K a b k)
    (hφ : ∀ (m n : ℕ) (h : m ≤ n) (y : SkeinAlgebra K t x m),
      φ n (incl t x h y) = HeckeAlgebra.incl a b h (φ m y)) :
    SkeinLimit K t x ≃ₐ[K] HeckeAlgebra.Limit K a b :=
  DirectLimit.Algebra.equivOfEquiv (fun _ _ h => incl t x h)
    (fun _ _ h => HeckeAlgebra.incl a b h) φ hφ

/-- The isomorphism of the limits restricts to the given isomorphism at every stage. -/
theorem limitEquiv_toSkeinLimit (φ : ∀ k : ℕ, SkeinAlgebra K t x k ≃ₐ[K] HeckeAlgebra K a b k)
    (hφ : ∀ (m n : ℕ) (h : m ≤ n) (y : SkeinAlgebra K t x m),
      φ n (incl t x h y) = HeckeAlgebra.incl a b h (φ m y)) (k : ℕ) (y : SkeinAlgebra K t x k) :
    limitEquiv φ hφ (toSkeinLimit t x k y) = HeckeAlgebra.toLimit a b k (φ k y) :=
  rfl

section Standard

variable (t s : Kˣ) (x q : K) (hx : (s : K) - (s : K)⁻¹ = x) (hq : (s : K) * s = q)

/-- Change from the skein normalization to the positive Hecke parameter. -/
noncomputable def stdEquiv (hx : (s : K) - (s : K)⁻¹ = x) (hq : (s : K) * s = q) (n : ℕ) :
    SkeinAlgebra K t x n ≃ₐ[K] HeckeAlgebra K (q - 1) q n :=
  (heckeEquiv (t : K) x t.ne_zero n).symm.trans
    (HeckeAlgebra.rescale (t⁻¹ * s⁻¹) (by
      rw [← hx, ← hq]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp) (by
      rw [← hq]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp))

theorem stdEquiv_generator {n : ℕ} (i : Fin (n - 1)) :
    stdEquiv t s x q hx hq n (ofBraid (t : K) x (generator n i)) =
      ((t : K)⁻¹ * (s : K)⁻¹) • HeckeAlgebra.T (q - 1) q i := by
  rw [stdEquiv, AlgEquiv.trans_apply, heckeEquiv_symm_generator, HeckeAlgebra.rescale_T]
  simp

theorem stdEquiv_incl {m n : ℕ} (h : m ≤ n) (y : SkeinAlgebra K t x m) :
    stdEquiv t s x q hx hq n (incl (t : K) x h y) =
      HeckeAlgebra.incl (q - 1) q h (stdEquiv t s x q hx hq m y) := by
  have he : (stdEquiv t s x q hx hq n).toAlgHom.comp (incl (t : K) x h) =
      (HeckeAlgebra.incl _ _ h).comp (stdEquiv t s x q hx hq m).toAlgHom :=
    ext_generator (t : K) x fun i => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, incl_generator, stdEquiv_generator,
        map_smul, HeckeAlgebra.incl_T]
  exact DFunLike.congr_fun he y

/-- The isomorphism of towers induces one on the direct limits. -/
noncomputable def stdLimitEquiv (hx : (s : K) - (s : K)⁻¹ = x) (hq : (s : K) * s = q) :
    SkeinLimit K t x ≃ₐ[K] HeckeAlgebra.Limit K (q - 1) q :=
  limitEquiv (stdEquiv t s x q hx hq) (fun _ _ => stdEquiv_incl t s x q hx hq)

end Standard
end SkeinAlgebra
end CatLib.Homfly
