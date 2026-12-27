/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section
/-! # The double centralizer of a semisimple algebra representation -/

namespace CatLib

variable {K : Type*} [Field K]

/-- The double centraliser theorem for the image of a semisimple algebra: an endomorphism that
commutes with all endomorphisms commuting with the image lies in the image. -/
theorem mem_range_of_commute {R M : Type*} [Ring R] [Algebra K R] [IsSemisimpleRing R]
    [AddCommGroup M] [Module K M] [Module.Finite K M] (φ : R →ₐ[K] Module.End K M)
    {f : Module.End K M} (h : ∀ g : Module.End K M, (∀ r, Commute g (φ r)) → Commute f g) :
    f ∈ φ.range := by
  let B := φ.range
  have : IsSemisimpleRing B :=
    RingHom.isSemisimpleRing_of_surjective φ.rangeRestrict.toRingHom φ.rangeRestrict_surjective
  have : Module.Finite (Module.End B M) M :=
    Module.Finite.of_restrictScalars_finite K (Module.End B M) M
  have hcomm : ∀ g : Module.End B M, Commute f (g.restrictScalars K) := fun g =>
    h _ fun r => LinearMap.ext fun m => g.map_smul (⟨φ r, r, rfl⟩ : B) m
  let fE : Module.End (Module.End B M) M :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun g m => LinearMap.congr_fun (hcomm g).eq m }
  obtain ⟨b, hb⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := B) (M := M) fE
  have he : (b : Module.End K M) = f := LinearMap.ext fun m => LinearMap.congr_fun hb m
  rw [← he]
  exact b.2

/-- The image of a finite-dimensional representation of a semisimple
algebra equals the centralizer of its centralizer. -/
theorem range_eq_doubleCentralizer {R M : Type*} [Ring R] [Algebra K R] [IsSemisimpleRing R]
    [AddCommGroup M] [Module K M] [Module.Finite K M] (φ : R →ₐ[K] Module.End K M) :
    φ.range = Subalgebra.centralizer K
      (Subalgebra.centralizer K (φ.range : Set (Module.End K M)) : Set (Module.End K M)) := by
  ext f
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro hf g hg
    exact (((Subalgebra.mem_centralizer_iff K).mp hg) f hf).symm
  · intro hf
    apply mem_range_of_commute φ
    intro g hg
    exact (hf g ((Subalgebra.mem_centralizer_iff K).mpr <| by
      rintro _ ⟨r, rfl⟩
      exact (hg r).symm)).symm

end CatLib
