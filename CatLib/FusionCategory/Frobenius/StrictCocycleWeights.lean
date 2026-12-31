/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:17:38 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.ExpandingCoefficients
public import CatLib.FusionCategory.Frobenius.SplittingOnIntervals
public import CatLib.FusionCategory.Frobenius.CocycleWeights

/-! # Strict weights for a fixed local system

Use the triangular extension of the whole cocycle family. A parameter
vector of modulus greater than one would move into the weight-one
coefficient space under the group action, violating the invariant
filtration. The pencil splitting test has removed the unit circle.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Spectrum Pencil Family
variable {r n ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V H : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    {ρ : Representation ℂ (GroupOf r n) V} {D : Chart Growth.first (GroupOf r n)}
    {f : FreePair} {σ : GroupOf r n →ₜ* GroupOf r n}
    {B : H →ₗ[ℂ] adicCocycles κ.toRingHom ρ} {A : End ℂ H}


omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ H] in
theorem seen (i : Injective B) {x : H} (e : x ≠ 0) :
    ∃ g, Family.value B g x ≠ 0 := by
  by_contra! h
  exact e (i (by rw [map_zero]; exact adicCocycles.ext fun g => by rw [map_zero]; exact h g))

theorem strictly_below (t : Testing κ p r n D f σ) (q : D.GoodPrime p) (ne : ℓ ≠ p)
    (c : PlaceContinuous κ.toRingHom ρ) (av : Avoids κ p ρ)
    (fix : ∀ g, ρ (σ g) = ρ g) (m : Presents B σ 1 A) (i : Injective B)
    {a : ℂ} (z : A.HasEigenvalue a) : ‖a‖ < 1 := by
  obtain ⟨x,hx⟩ := z.exists_hasEigenvector
  obtain ⟨g,hg⟩ := seen i hx.2
  let L : End ℂ (V × H) := (1 : End ℂ V).prodMap A
  have l : IsUnit L := by
    have j : Injective L := by
      intro b d e
      have a := congrArg Prod.fst e
      have k := congrArg Prod.snd e
      exact Prod.ext a (((End.isUnit_iff A).mp m.unit).1 k)
    exact (End.isUnit_iff L).mpr ⟨j,LinearMap.surjective_of_injective j⟩
  have a₁ := Family.cont B c
  have a₂ := avoids_of_primary q.1 a₁
    (Family.primary B ((Nat.coprime_primes Fact.out q.1).mpr ne) c av)
  have w : Bounds κ p (extension B) f := ⟨t.coherent,t.weighted,a₁,a₂⟩
  have r : Framed (extension B) f L := framed_of_transport t l
    (m.moves.block (fun h => by rw [one_mul,mul_one,fix]))
  have hx' : ((0:V),x) ∈ above L ‖a‖ := by
    apply included (a := a) _ le_rfl
    apply End.eigenspace_le_maxGenEigenspace
    rw [End.mem_eigenspace_iff]
    exact Prod.ext (smul_zero a).symm hx.apply_eq_smul
  have hy : (Family.value B g x,(0:H)) ∈ above L ‖a‖ := by
    have k : extension B g (0,x) ∈ above L ‖a‖ :=
      w.invariant r ⟨extension B g,Regular.mem _ _⟩ _ _ hx'
    simpa only [Family.apply,map_zero,zero_add,Prod.mk_sub_mk,sub_zero,sub_self]
      using (above L ‖a‖).sub_mem k hx'
  have y : (Family.value B g x,(0:H)) ∈ L.maxGenEigenspace 1 := by
    apply End.eigenspace_le_maxGenEigenspace
    rw [End.mem_eigenspace_iff,one_smul]
    exact Prod.ext rfl (map_zero A)
  have le := threshold y (fun e => hg (congrArg Prod.fst e)) hy
  rw [norm_one] at le
  apply lt_of_le_of_ne le
  intro e
  have j := LinearMap.injective_iff_surjective.mpr m.separated
  apply hx.2
  apply j
  rw [map_zero,Spectrum.diff,LinearMap.sub_apply,End.one_apply,
    radial_apply (End.eigenspace_le_maxGenEigenspace hx.1),e,Complex.ofReal_one,one_smul,sub_self]

end CatLib.Frobenius.Growth.Torus
