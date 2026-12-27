/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1462.
-/
module

public import CatLib.AlgebraicTopology.Blob.CutChains
public import CatLib.CategoryTheory.Homological.StrictHomology

@[expose] public section

/-! # Homology of a chain complex represented as blob chains -/

namespace CatLib.BlobComplex
open CategoryTheory

universe w

variable {k : Type*} [CommRing k] (K : ChainComplex (ModuleCat.{w} k) ℕ)

/-- A chain complex that embeds as the blob chains computes their homology. -/
theorem exists_homologyEquiv_blobHomology_of_range {β O F : Type*} [LinearOrder β]
    [AddCommGroup F] [Module k F] {A : Finset β → Finset O → Submodule k F}
    (o : ∀ m, K.X m →ₗ[k] (Finset β →₀ F)) (hinj : ∀ m, Function.Injective (o m))
    (hrange : ∀ m, LinearMap.range (o m) = blobChains A m)
    (hd : ∀ m x, o m ((K.d (m + 1) m).hom x) = boundary k β F (o (m + 1) x)) (n : ℕ) :
    Nonempty ((K.homology n : Type w) ≃ₗ[k] BlobHomology A n) := by
  obtain ⟨e⟩ := exists_homologyIso_degreeHomology K n
  let Z := degreeCycles (G := fun i => K.X i) (fun i => (K.d (i + 1) i).hom) n
  have hZ (q : K.X n) : q ∈ Z ↔ o n q ∈ blobCycles A n := by
    have hq : o n q ∈ blobChains A n := hrange n ▸ LinearMap.mem_range_self _ q
    cases n with
    | zero =>
      exact ⟨fun _ => ⟨hq, LinearMap.mem_ker.2 (Finsupp.ext fun S =>
        boundary_apply_eq_zero fun T hT => (hq T).2 (by omega))⟩, fun _ => Submodule.mem_top⟩
    | succ m =>
      refine ⟨fun h => ⟨hq, ?_⟩, fun h => LinearMap.mem_ker.2 (hinj m ?_)⟩
      · exact LinearMap.mem_ker.2 ((hd m q).symm.trans
          ((congrArg (o m) (LinearMap.mem_ker.1 h)).trans (map_zero _)))
      · exact (hd m q).trans ((LinearMap.mem_ker.1 h.2).trans (map_zero _).symm)
  let ψ : Z →ₗ[k] BlobHomology A n := (Submodule.mkQ _).comp
    (LinearMap.codRestrict _ ((o n).comp Z.subtype) fun z => (hZ z.1).1 z.2)
  have hψ : Function.Surjective ψ := fun y => by
    obtain ⟨⟨c, hc, hc0⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨q, rfl⟩ := (hrange n).ge hc
    exact ⟨⟨q, (hZ q).2 ⟨hc, hc0⟩⟩, rfl⟩
  have hker : LinearMap.ker ψ =
      (LinearMap.range (K.d (n + 1) n).hom).comap Z.subtype := by
    ext ⟨q, hq⟩
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨c, hc, hcq⟩
      obtain ⟨p, rfl⟩ := (hrange (n + 1)).ge hc
      exact ⟨p, hinj n ((hd n p).trans hcq)⟩
    · rintro ⟨p, hp⟩
      exact ⟨o (n + 1) p, hrange (n + 1) ▸ LinearMap.mem_range_self _ p,
        (hd n p).symm.trans (congrArg (o n) hp)⟩
  exact ⟨e.trans ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (ψ.quotKerEquivOfSurjective hψ))⟩

end CatLib.BlobComplex
