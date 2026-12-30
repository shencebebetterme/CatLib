/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:58:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalExtension

/-! # Pullback from a principal open to the spectrum of a field

Choose a lift of the point to the normalization. Field automorphisms
move the lift by Galois elements. The latter are unique modulo inertia.
Closedness and compactness give continuity of the resulting homomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension
open Set

variable {R A F K L : Type} [CommRing R] [Group A]
  {P : NormalExtension R} {D : R} {π : P.G →* A}
  [TopologicalSpace A] [Field K] [Field L] [Algebra K L]

/-- A map induced by a chosen point upstairs. -/
structure Specialization (π : P.G →* A) (x : R →+* K) (L : Type) [Field L] [Algebra K L] where
  point : P.S →+* L
  above : ∀ r, point (algebraMap R _ r) = algebraMap K L (x r)
  map : Gal(L/K) →* A
  cont : Continuous map
  lift : ∀ g, ∃ a : P.G, π a = map g ∧ ∀ s, point (a • s) = g (point s)

variable [Algebra.IsIntegral K L]

private theorem relation_closed (y : P.S →+* L) :
    IsClosed {b : Gal(L/K) × P.G | ∀ s, y (b.2 • s) = b.1 (y s)} := by
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro s
  have u := ((P.locally s).comp_continuous
    (continuous_snd (X := Gal(L/K)))).comp y
  have v := (generic_locally_constant (K := K) (y s)).comp_continuous
    (continuous_fst (Y := P.G))
  have e := ((u.prodMk v).comp fun z => z.1 - z.2).isClosed_fiber 0
  simpa only [Function.comp_def,sub_eq_zero] using e

theorem Unramified.specialize_at (h : P.Unramified D π) (c : Continuous π)
    (x : R →+* K) (nz : x D ≠ 0) (y : P.S →+* L)
    (hy : ∀ r, y (algebraMap R _ r) = algebraMap K L (x r)) :
    ∃ T : Specialization π x L, T.point = y := by
  have n : y (algebraMap R _ D) ≠ 0 := by
    rw [hy]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr nz
  have moves (g : Gal(L/K)) : ∃ a : P.G, ∀ s, y (a • s) = g (y s) := by
    exact P.transitive (g.toRingEquiv.toRingHom.comp y) y fun r => by
      change g (y (algebraMap R _ r)) = y (algebraMap R _ r)
      rw [hy,g.commutes]
  choose a act using moves
  let t : Gal(L/K) →* A :=
    { toFun := fun g => π (a g)
      map_one' := (h.eq n (a := a 1) (b := 1)
        (fun s => by rw [act,one_smul]; rfl)).trans (map_one _)
      map_mul' := fun g k => (h.eq n (a := a (g*k)) (b := a g * a k)
        (fun s => by rw [act,mul_smul,act,act]; rfl)).trans (map_mul _ _ _) }
  refine ⟨⟨y,hy,t,?_,fun g => ⟨a g,rfl,act _⟩⟩,rfl⟩
  rw [continuous_iff_isClosed]
  intro C cl
  let I := {b : Gal(L/K) × P.G | ∀ s, y (b.2 • s) = b.1 (y s)}
  have e : t ⁻¹' C = Prod.fst '' (I ∩ (π ∘ Prod.snd) ⁻¹' C) := by
    ext g
    constructor
    · intro m
      exact ⟨(g,a g),⟨act g,m⟩,rfl⟩
    rintro ⟨⟨g,b⟩,⟨e,m⟩,rfl⟩
    have eq : t g = π b := h.eq n (fun s => (act g s).trans (e s).symm)
    rw [mem_preimage,eq]
    exact m
  rw [e]
  exact isClosedMap_fst_of_compactSpace _
    ((relation_closed y).inter (cl.preimage (c.comp continuous_snd)))

theorem Unramified.specialize (h : P.Unramified D π) (c : Continuous π)
    (x : R →+* K) (nz : x D ≠ 0) (L : Type) [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] [IsAlgClosed L] : Nonempty (Specialization π x L) := by
  obtain ⟨y,hy⟩ := P.extend_point ((algebraMap K L).comp x)
  obtain ⟨T,_⟩ := h.specialize_at c x nz y hy
  exact ⟨T⟩

end NormalExtension

end CatLib.Frobenius.External.Companion.Affine
