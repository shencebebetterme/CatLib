/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Wenzl.Radical
public import CatLib.BraidGroup.Hecke.MarkovRelations
public import CatLib.OperatorAlgebra.VonNeumann.TracialAF.Model
public import CatLib.OperatorAlgebra.VonNeumann.TowerGNSUnique

@[expose] public section
/-!
# The subfactor of the trace of the path model

At `q = exp (2 π i / l)` and `2 ≤ k ≤ l - 2` the positive Markov trace with weight
`η = (q - q ^ k) / ((1 + q) (1 - q ^ k))` has a GNS representation in which the whole tower
generates a hyperfinite factor of type II₁ and the generators of positive index a hyperfinite
subfactor of index `sin² (k π / l) / sin² (π / l)`.

## Main results

* `CatLib.HeckeAlgebra.Wenzl.exists_gns_subfactor`: the representation and the subfactor.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace CatLib.HeckeAlgebra

namespace Wenzl

variable {l k : ℕ} [NeZero l]

/-- The parameter of the trace is neither the parameter nor `-1`. -/
theorem markovParam_mul_self_ne (hk : 2 ≤ k) (hkl : k + 2 ≤ l) :
    (root l - 1) * markovParam l k + root l ≠ markovParam l k * markovParam l k := by
  have h3 : root l ^ k - 1 ≠ 0 := sub_ne_zero.2 (root_pow_ne_one (by omega) (by omega))
  have hq0 : root l ≠ 0 := by rw [← half_mul_half]; exact mul_ne_zero half_ne_zero half_ne_zero
  intro h
  have h' : (markovParam l k - root l) * (markovParam l k + 1) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.1 h' with e | e
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine root_pow_ne_one (m := j) (l := l) (by omega) (by omega) (mul_left_cancel₀ hq0 ?_)
    rw [markovParam, sub_eq_zero, div_eq_iff h3] at e
    linear_combination -e
  · refine root_pow_ne_one (m := k + 1) (l := l) (by omega) (by omega) ?_
    rw [markovParam, ← eq_neg_iff_add_eq_zero, div_eq_iff h3] at e
    linear_combination e

/-- The index as an expression in the parameter. -/
theorem index_inv_eq (hk : 1 ≤ k) (hkl : k < l) :
    (((Real.sin (Real.pi * k / l) ^ 2 / Real.sin (Real.pi / l) ^ 2 : ℝ)) : ℂ)⁻¹ =
      root l ^ (k - 1) * (root l - 1) ^ 2 / (root l ^ k - 1) ^ 2 := by
  have e1 := root_pow_sub_one (l := l) 1
  rw [pow_one, pow_one, Nat.cast_one, mul_one] at e1
  rw [e1, root_pow_sub_one, ← half_mul_half, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_pow, inv_div]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h0 := pow_ne_zero j (half_ne_zero (l := l))
  have h1 := half_ne_zero (l := l)
  have hs : (Real.sin (Real.pi * (j + 1 : ℕ) / l) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (by
      simpa [SlTwo.Height.sn] using (SlTwo.Height.sn_pos (a := j+1) (by omega) hkl).ne')
  rw [Nat.add_sub_cancel, pow_succ (half l)]
  field_simp
  ring

/-- The image of a generator under the star operation is its inverse, spelt out. -/
theorem starGen_root (hl : 3 ≤ l) {n : ℕ} (i : Fin (n - 1)) :
    starGen (root l) i = (root l)⁻¹ • (T (root l - 1) (root l) i -
      (root l - 1) • (1 : HeckeAlgebra ℂ (root l - 1) (root l) n)) := by
  have hc : conj (root l) = (root l)⁻¹ := eq_inv_of_mul_eq_one_right root_mul_conj
  have hq := one_add_root_ne_zero hl
  have hq0 : root l ≠ 0 := by rw [← half_mul_half]; exact mul_ne_zero half_ne_zero half_ne_zero
  simp only [starGen, starA, starB, hc]
  match_scalars <;> field_simp <;> ring

variable (hl : 3 ≤ l) (hk : 2 ≤ k) (hkl : k + 2 ≤ l)
  {tr : Limit ℂ (root l-1) (root l) →ₗ[ℂ] ℂ}
  (ht : IsMarkovTrace (root l) tr) (hw : tr (toLimit _ _ 2 (idem (root l) 0)) = eta l k)

include hl hk hkl ht hw

/-- **The subfactor.** The trace has a GNS representation in which the tower generates a
hyperfinite factor of type II₁ with a trace extending it, and the generators of positive index a
hyperfinite subfactor of index `sin² (k π / l) / sin² (π / l)`. -/
theorem exists_gns_subfactor.{u} :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : ∀ n, HeckeAlgebra ℂ (root l - 1) (root l) n →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
      (M N : VonNeumannAlgebra H),
      CatLib.Subfactor.IsTowerGNS (fun n => incl (root l - 1) (root l) n.le_succ)
        (fun n => conjStar hl n) (fun n => tr.comp (toLimit _ _ n).toLinearMap) π Ω ∧
      (M : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (⋃ n, Set.range (π n))) ∧
      (N : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
        ((⋃ n, π n '' {a | ∃ i : Fin (n - 1), 1 ≤ i.val ∧ a = T _ _ i}) ∪
          star '' ⋃ n, π n '' {a | ∃ i : Fin (n - 1), 1 ≤ i.val ∧ a = T _ _ i})) ∧
      M.IsIIOneFactor ∧ M.IsHyperfinite ∧
      (∃ τ, M.IsTrace τ ∧ ∀ n x, τ (π n x) = tr (toLimit _ _ n x)) ∧
      N ≤ M ∧ N.IsIIOneFactor ∧ N.IsHyperfinite ∧
      VonNeumannAlgebra.jonesIndex N M =
        ENNReal.ofReal (Real.sin (Real.pi * k / l) ^ 2 / Real.sin (Real.pi / l) ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  have hkl' : k < l := by omega
  have hone := one_add_root_ne_zero (l := l) hl
  have hmod : conj (root l) = root l ∨ root l * conj (root l) = 1 := Or.inr root_mul_conj
  have hq0 : root l ≠ 0 := by rw [← half_mul_half]; exact mul_ne_zero half_ne_zero half_ne_zero
  let s := limitStarAnti (root l) hone hmod
  have hs : ∀ n x, s (toLimit _ _ n x) = toLimit _ _ n (conjStar hl n x) :=
    limitStarAnti_toLimit (root l) hone hmod
  let := limitStarRing (root l) hone hmod
  have := limitStarModule hone hmod
  have h1 := ht.1
  have h2 := ht.2.1
  have et : tr = limitTrace hl hk1 hkl' := (limitTrace_iff hl hk1 hkl' tr).mp ⟨ht,hw⟩
  have hpos : ∀ y, 0 ≤ tr (star y * y) := by
    rw [et]
    exact limit_trace_nonneg hl hk1 hkl'
  have htrstar : ∀ y, tr (star y) = conj (tr y) := fun y => by
    obtain ⟨n, x, rfl⟩ := exists_toLimit_eq _ _ y
    rw [et]
    exact trace_conjStar hl hk1 hkl' x
  -- the generators
  set S : Set (Limit ℂ (root l - 1) (root l)) :=
    ⋃ n, Set.range fun i : Fin (n - 1) => toLimit _ _ n (T (root l - 1) (root l) i)
  have hgen : Algebra.adjoin ℂ S = ⊤ := eq_top_iff.2 fun y _ => by
    obtain ⟨n, x, rfl⟩ := exists_toLimit_eq _ _ y
    have hx : x ∈ Algebra.adjoin ℂ (Set.range (T (root l - 1) (root l) (n := n))) := by
      rw [adjoin_range_T]; exact Algebra.mem_top
    have := (Subalgebra.mem_map (f := toLimit (root l - 1) (root l) n)).2 ⟨x, hx, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at this
    exact Algebra.adjoin_mono (Set.subset_iUnion (fun n => Set.range fun i : Fin (n - 1) =>
      toLimit (root l - 1) (root l) n (T (root l - 1) (root l) i)) n) this
  have hS : ∀ a ∈ S, star a * a * (star a * a) = star a * a := by
    rintro a ha
    obtain ⟨n, i, rfl⟩ := Set.mem_iUnion.1 ha
    show s _ * _ * (s _ * _) = s _ * _
    rw [hs, ← map_mul, (conjStar_T_inverse hl i).1, map_one, one_mul]
  obtain ⟨K, _, _, _, D, π, hπsurj, hπtr, hfaith⟩ := TracialData.exists_of_tracial.{u,0}
    tr h1 h2 htrstar hpos S hgen hS
  let u : ℕ → D.alg := fun i => π (toLimit _ _ (i + 2) (T _ _ (n := i + 2) (Fin.last i)))
  have hu : ∀ (n : ℕ) (i : Fin (n - 1)),
      π (toLimit _ _ n (T (root l - 1) (root l) i)) = u i.val := fun n i => by
    have hi : i.val + 2 ≤ n := by omega
    show _ = π _
    rw [← toLimit_incl (root l - 1) (root l) hi, incl_T]
    rfl
  have hlevel : ∀ n, (π.toAlgHom.comp (toLimit (root l - 1) (root l) (n + 1))).range =
      Algebra.adjoin ℂ (u '' Set.Iio n) := fun n => by
    rw [range_eq_adjoin]
    congr 1
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, Set.mem_Iio.2 i.isLt, (hu _ i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, hu (n + 1) ⟨i, hi⟩⟩
  have hq : ∀ i, u i * u i = (root l - 1) • u i + root l • 1 := fun i => by
    simp only [u]
    rw [← map_mul π, ← map_mul, T_mul_self, map_add, map_add, map_smul, map_smul,
      Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_one]
  have hb : ∀ i, u i * u (i + 1) * u i = u (i + 1) * u i * u (i + 1) := fun i => by
    have h := congrArg (fun a => π (toLimit _ _ (i + 3) a))
      (T_braid (root l - 1) (root l) (n := i + 3) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl)
    simpa only [map_mul, hu] using h
  have hc : ∀ i j, i + 2 ≤ j → u i * u j = u j * u i := fun i j hij => by
    have h := congrArg (fun a => π (toLimit _ _ (j + 2) a))
      (T_comm (root l - 1) (root l) (n := j + 2) ⟨i, by omega⟩ ⟨j, by omega⟩ hij)
    simpa only [map_mul, hu] using h
  have hstar : ∀ i, star (u i) = (root l)⁻¹ • (u i - (root l - 1) • 1) := fun i => by
    show star (π _) = _
    rw [← map_star]
    show π (s _) = _
    rw [hs, conjStar, starAnti_T, starGen_root hl]
    simp only [map_smul, map_sub, map_one]
    rfl
  have hright : ∀ n, ∀ w ∈ Algebra.adjoin ℂ (u '' Set.Iio n),
      D.tr (w * u n) = SignStep.zParam (root l) k * D.tr w := fun n w hw => by
    rw [← hlevel] at hw
    obtain ⟨x, rfl⟩ : ∃ x, π (toLimit (root l - 1) (root l) (n + 1) x) = w := hw
    show D.tr (π _ * π _) = markovParam l k * D.tr (π _)
    rw [← map_mul, hπtr, hπtr, et,
      ← toLimit_incl (root l - 1) (root l) (Nat.le_succ (n + 1)) x, ← map_mul, limitTrace_apply,
      toLimit_incl, limitTrace_apply]
    simpa only [map_one, mul_one] using trace_markov hl hk1 hkl' x 1
  have hz := markovParam_mul_self_ne (l := l) hk hkl
  have hN := MarkovSequence.isIIOneFactor_succ_of_relations hq0 hq hb hc hstar hright hfaith hz
  have hM := MarkovSequence.isIIOneFactor_of_relations hq0 hq hb hc hstar hright hfaith hz
  have hfin := Sequence.finiteDimensional_adjoin_Iio hq hb hc
  have hsinl : 0 < Real.sin (Real.pi / l) := by
    simpa [SlTwo.Height.sn] using SlTwo.Height.sn_pos (a := 1) (n := l) (by omega) (by omega)
  have hsink : 0 < Real.sin (Real.pi * k / l) := by
    simpa [SlTwo.Height.sn] using SlTwo.Height.sn_pos hk1 hkl'
  let ρ := fun n => (D.repHom.toAlgHom.comp π.toAlgHom).comp (toLimit (root l - 1) (root l) n)
  have hρu : ∀ (n : ℕ) (i : Fin (n - 1)),
      ρ n (T (root l - 1) (root l) i) = D.rep (u i.val) := fun n i => congrArg D.rep (hu n i)
  have hall : ∀ a : D.alg, a ∈ MarkovSequence.starGens u Set.univ := fun a => by
    obtain ⟨y, rfl⟩ := hπsurj a
    obtain ⟨n, x, rfl⟩ := exists_toLimit_eq _ _ y
    refine (MarkovSequence.mem_starGens_iff hstar).2 ?_
    rw [← toLimit_incl (root l - 1) (root l) n.le_succ x]
    exact Algebra.adjoin_mono (Set.image_mono (Set.subset_univ (Set.Iio n)))
      ((hlevel n).le ⟨_, rfl⟩)
  have hbic : ∀ B : StarSubalgebra ℂ D.alg, (D.subAlg B : Set (D.Space →L[ℂ] D.Space)) =
      Set.centralizer (Set.centralizer (B.map D.repHom : Set (D.Space →L[ℂ] D.Space))) :=
    fun B => Set.ext fun y =>
      ⟨fun hy => VonNeumannAlgebra.mem_centralizer_centralizer_of_mem_bicommutant hy,
      fun hy => VonNeumannAlgebra.mem_bicommutant_iff.2 fun g hg => hy g fun a ha => hg a ha⟩
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, ρ, D.Ω,
    D.subAlg (MarkovSequence.starGens u Set.univ),
    D.subAlg (MarkovSequence.starGens u (Set.Ici 1)), ?_, ?_, ?_, hM,
    MarkovSequence.isHyperfinite hstar hfin _, ⟨_, TracialData.isTrace_subAlg _, fun n x => ?_⟩,
    TracialData.subAlg_mono fun a _ => hall a, hN, MarkovSequence.isHyperfinite hstar hfin _,
    MarkovSequence.jonesIndex_of_relations hq0 hk (fun m hm hmk => root_pow_ne_one hm (by omega))
      hq hb hc hstar hright hfaith hN.1 (by positivity) (index_inv_eq hk1 hkl')⟩
  · refine ⟨fun n c a b => ?_, fun n => starAnti_mul hone hmod,
      fun n => starAnti_starAnti hone hmod, fun n a => (starAnti_incl hone hmod _ a).symm,
      fun n a => ?_, fun n a => ?_, fun n a => ?_, ?_⟩
    · simp only [conjStar, starAnti_add, starAnti_smul]
    · show D.repHom (π (toLimit _ _ (n + 1) (incl _ _ _ a))) = _
      rw [toLimit_incl]
      rfl
    · show D.repHom (π (toLimit _ _ n (conjStar hl n a))) = star (D.repHom (π (toLimit _ _ n a)))
      rw [← hs, ← map_star, ← map_star]
      rfl
    · exact (D.inner_Ω_rep _).trans (hπtr _)
    · refine eq_top_iff.2 fun ξ _ => ?_
      refine closure_mono ?_ (D.denseRange_vec ξ)
      rintro _ ⟨a, rfl⟩
      obtain ⟨y, rfl⟩ := hπsurj a
      obtain ⟨n, x, rfl⟩ := exists_toLimit_eq _ _ y
      exact Submodule.subset_span ⟨n, x, (D.rep_Ω _).symm⟩
  · rw [hbic]
    congr 2
    ext y
    constructor
    · intro hy
      obtain ⟨a, -, rfl⟩ := StarSubalgebra.mem_map.mp hy
      obtain ⟨b, rfl⟩ := hπsurj a
      obtain ⟨n, x, rfl⟩ := exists_toLimit_eq _ _ b
      exact Set.mem_iUnion.2 ⟨n, x, rfl⟩
    · intro hy
      obtain ⟨n, x, rfl⟩ := Set.mem_iUnion.1 hy
      exact StarSubalgebra.mem_map.mpr ⟨_, hall _, rfl⟩
  · have hT : (⋃ n, ρ n '' {a | ∃ i : Fin (n - 1), 1 ≤ i.val ∧ a = T _ _ i}) =
        D.repHom '' (u '' Set.Ici 1) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · rintro ⟨n, _, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, hi, rfl⟩, (hρu n i).symm⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i + 2, _, ⟨Fin.last i, hi, rfl⟩, hρu (i + 2) (Fin.last i)⟩
    rw [hbic, MarkovSequence.starGens, StarAlgHom.map_adjoin, hT]
    congr 1
    refine subset_antisymm ?_ ?_
    · refine Set.centralizer_subset (Set.union_subset (StarAlgebra.subset_adjoin ℂ _) ?_)
      rintro _ ⟨a, ha, rfl⟩
      exact star_mem (StarAlgebra.subset_adjoin ℂ _ ha)
    · refine (Set.subset_centralizer_centralizer).trans (Set.centralizer_subset fun a ha => ?_)
      have h := StarAlgebra.adjoin_le_centralizer_centralizer ℂ _ ha
      rwa [← SetLike.mem_coe, StarSubalgebra.coe_centralizer_centralizer, ← Set.image_star] at h
  · exact (D.inner_Ω_rep _).trans (hπtr _)


/-- Wenzl's subfactor and its Jones index are independent of the chosen
cyclic GNS representation of the Hecke tower. The smaller factor is
generated by the positive-index braid generators. -/
theorem jonesIndex_of_towerGNS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : ∀ n, HeckeAlgebra ℂ (root l - 1) (root l) n →ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (h : CatLib.Subfactor.IsTowerGNS (fun n => incl (root l - 1) (root l) n.le_succ)
      (fun n => conjStar hl n) (fun n => tr.comp (toLimit _ _ n).toLinearMap) π Ω) :
    let S := ⋃ n, π n '' {a | ∃ i : Fin (n - 1), 1 ≤ i.val ∧ a = T _ _ i}
    ∃ M N : VonNeumannAlgebra H,
      (M : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (⋃ n, Set.range (π n))) ∧
      (N : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (S ∪ star '' S)) ∧
      M.IsIIOneFactor ∧ M.IsHyperfinite ∧
      (∃ τ, M.IsTrace τ ∧ ∀ n x, τ (π n x) = tr (toLimit _ _ n x)) ∧
      N ≤ M ∧ N.IsIIOneFactor ∧ N.IsHyperfinite ∧
      VonNeumannAlgebra.jonesIndex N M =
        ENNReal.ofReal (Real.sin (Real.pi * k / l) ^ 2 / Real.sin (Real.pi / l) ^ 2) := by
  obtain ⟨K, _, _, _, ρ, Ξ, M, N, hgns, hM, hN, hMf, hMh, hτ, hle, hNf, hNh, hd⟩ :=
    exists_gns_subfactor.{0} hl hk hkl ht hw
  exact hgns.exists_pair_transfer h _ hM hN hMf hMh hτ hle hNf hNh hd

end Wenzl

end CatLib.HeckeAlgebra
