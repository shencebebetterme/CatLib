/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:05:22 +08:00
-/
import integrations.gln.Blocks
import integrations.gln.Twist

/-! # Unramified companions of restrictions to vertical curves

Finite determinant is required only for the irreducible systems in
the decomposition. A single test at the target place controls every
constant twist in that decomposition.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands CommonElement

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {p ℓ d : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

theorem transfer_reducible (lc : LC) (k0 : K0) (hK : B.IsFunField ka K)
    (hp : (p : ka) ≠ 0) (hl : (ℓ : ka) ≠ 0) (e : PadicAlgCl p →+* PadicAlgCl ℓ)
    (σ : Gal K p d) (f : (σ.Ram ka).Finite) {v : P ka K} {x : GK K}
    (hx : x ∈ (places ka K).frobenius v)
    (u : ∀ z ∈ (σ.ρ x).val.charpoly.roots, ‖e z‖ = 1) :
    ∃ M : GK K →* GL (Fin d) (PadicAlgCl ℓ), (Continuous fun g => (M g).val) ∧
      ∀ w : P ka K, σ.Unr w → (places ka K).Unramified M w ∧
        ∀ y ∈ (places ka K).frobenius w,
          (M y).val.charpoly.roots = (σ.ρ y).val.charpoly.roots.map e := by
  obtain ⟨s,hs,g,hg,rfl⟩ := hx
  obtain ⟨N,r,τ,a,dim,b,c⟩ := decompose k0 hK hp e σ f
    (B2.one_le_place_degree ‹_› hK v) (actsAsPowerOnRootsOfUnity_of_frobAt hK v hs hg) u
  choose χ ct ut val using fun i => constant_twist hK v (b i).2.1
  choose π _ un roots using fun i => companion_of_LC lc hK hp hl (τ i) (b i).1 e
  obtain ⟨M,cm,ker,eq⟩ := twisted_sum dim (fun i => (π i).ρ) χ (fun i => (π i).cont) ct
  refine ⟨M,cm,fun w hw => ⟨?_,?_⟩⟩
  · rintro y ⟨t,ht,hm⟩
    apply ker
    · exact fun i => ((un i w).mpr ((b i).2.2 w hw)) t ht y hm
    · exact fun i => ut i w y ⟨t,ht,hm⟩
  rintro _ ⟨t,ht,y,hy,rfl⟩
  have deg := actsAsPowerOnRootsOfUnity_of_frobAt hK w ht hy
  rw [eq,c y w.deg deg,← Multiset.coe_mapAddMonoidHom,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨A,hA,hπ,_⟩ := roots i w ((b i).2.2 w hw)
  rw [roots_charpoly_smul_eq_map _ (Units.ne_zero _),val i y w.deg deg,hπ.2 t ht y hy,
    hA.2 t ht y hy,Multiset.coe_mapAddMonoidHom,Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,map_mul,map_pow]

end CatLib.Frobenius.Gln
