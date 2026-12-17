/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:47:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpanningLattice
public import CatLib.NumberTheory.TraceLattice
public import CatLib.NumberTheory.IntegralAway
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A number field from the character of a complex representation

Take a basis of the image algebra among the group operators. The
trace pairing is nondegenerate, so the Gram matrix recovers the
coefficients of right multiplication by each generator. This bounds
the field of all translated character values by finitely many of them.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype ι] (ρ : Representation ℂ G V) [ρ.IsSemisimpleRepresentation]
    (s : ι → G)

local notation "B" => ρ ∘ s
local notation "tr" => LinearMap.trace ℂ V

omit [Fintype ι] in
theorem trace_basis_separates (span : Submodule.span ℂ (Set.range B) =
    Submodule.span ℂ (Set.range ρ)) {X : End ℂ V}
    (hx : X ∈ Submodule.span ℂ (Set.range ρ))
    (test : ∀ i, tr (B i * X) = 0) : X = 0 := by
  apply trace_separates_image ρ hx
  rw [← span]
  intro Y hy
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact test i
  | zero => rw [zero_mul,map_zero]
  | add _ _ _ _ a b => rw [add_mul,map_add,a,b,zero_add]
  | smul r _ _ a => rw [Algebra.smul_mul_assoc,map_smul,a,smul_zero]

private theorem solve (K : IntermediateField ℚ ℂ)
    (span : Submodule.span ℂ (Set.range B) = Submodule.span ℂ (Set.range ρ))
    (li : LinearIndependent ℂ B) (entries : ∀ i j, tr (B i * B j) ∈ K)
    (X : End ℂ V) (hx : X ∈ Submodule.span ℂ (Set.range ρ))
    (test : ∀ i, tr (B i * X) ∈ K) :
    ∃ c : ι → K, X = ∑ j, (c j : ℂ) • B j := by
  let M : Matrix ι ι K := fun i j => ⟨_,entries i j⟩
  let f (c : ι → K) := ∑ j, (c j : ℂ) • B j
  have mem (c) : f c ∈ Submodule.span ℂ (Set.range ρ) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self (s j)))
  have ev (c : ι → K) (i) : (M.mulVec c i : ℂ) = tr (B i * f c) := by
    change (↑(∑ j, M i j * c j) : ℂ) = _
    simp only [f,IntermediateField.coe_sum,IntermediateField.coe_mul,Finset.mul_sum,
      Algebra.mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have inj : Function.Injective M.mulVec := by
    intro x y eq
    have eq' : f x = f y := by
      apply sub_eq_zero.mp
      apply trace_basis_separates ρ s span (Submodule.sub_mem _ (mem x) (mem y))
      intro i
      rw [mul_sub,map_sub,← ev,← ev,eq,sub_self]
    have e : (fun j => (x j : ℂ)) = (fun j => (y j : ℂ)) := by
      apply (linearIndependent_iff_injective_fintypeLinearCombination.mp li)
      simpa only [Fintype.linearCombination_apply,f] using eq'
    exact funext fun j => Subtype.ext (congrFun e j)
  obtain ⟨c,hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp inj)) (fun i => ⟨_,test i⟩)
  refine ⟨c,sub_eq_zero.mp (trace_basis_separates ρ s span (Submodule.sub_mem _ hx (mem c)) ?_)⟩
  intro i
  rw [mul_sub,map_sub,← ev,hc]
  exact sub_self _

private theorem common_denominator (K : IntermediateField ℚ ℂ) [NumberField K]
    (t : Set K) (ft : t.Finite) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ t, (x : ℂ) ∈ integralAway d := by
  have : Algebra.IsAlgebraic ℤ K := ⟨fun z =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
  obtain ⟨m,hm,int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ ft.toFinset
  refine ⟨m.natAbs,Int.natAbs_pos.mpr hm,fun x hx => ⟨1,?_⟩⟩
  have hi := (isIntegral_algebraMap_iff («B» := ℂ)).mpr (int x (ft.mem_toFinset.mpr hx))
  rw [zsmul_eq_mul,map_mul,map_intCast] at hi
  rcases Int.eq_nat_or_neg m with ⟨a,rfl|rfl⟩
  · simpa using hi
  · simpa using hi.neg

theorem translated_denominators [Group.FG G]
    (span : Submodule.span ℂ (Set.range B) = Submodule.span ℂ (Set.range ρ))
    (li : LinearIndependent ℂ B) (alg : ∀ g, IsAlgebraic ℚ (tr (ρ g))) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∃ d : ℕ, 0 < d ∧
      ∀ i g, tr (B i * ρ g) ∈ K ∧ tr (B i * ρ g) ∈ integralAway d := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let := fin.to_subtype
  let t := Set.range s ∪ Set.range (fun p : ι × ι => s p.1 * s p.2) ∪
    Set.range (fun p : ι × ι × S => s p.1 * (s p.2.1 * p.2.2.val))
  have ft : t.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let R := (fun g => tr (ρ g)) '' t
  let := (ft.image (fun g => tr (ρ g))).to_subtype
  let K := IntermediateField.adjoin ℚ R
  let fd : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨g,_,rfl⟩
    exact (alg g).isIntegral)
  have mem (g) (h : g ∈ t) : tr (ρ g) ∈ K :=
    IntermediateField.subset_adjoin _ _ ⟨g,h,rfl⟩
  have entry (i j) : tr (B i * B j) ∈ K := by
    simpa only [Function.comp_apply,map_mul] using mem (s i * s j) (.inl (.inr ⟨(i,j),rfl⟩))
  let nf : NumberField K := { to_finiteDimensional := fd }
  have coords (i : ι) (x : S) : ∃ c : ι → K, ρ (s i * x.val) = ∑ j, (c j : ℂ) • B j := by
    apply solve ρ s K span li entry _ (Submodule.subset_span (Set.mem_range_self _))
    intro j
    rw [Function.comp_apply,← map_mul]
    exact mem _ (.inr ⟨(j,i,x),rfl⟩)
  choose c hc using coords
  let b (i : ι) : K := ⟨_,mem (s i) (.inl (.inl ⟨i,rfl⟩))⟩
  let u (p : ι × S × ι) := c p.1 p.2.1 p.2.2
  obtain ⟨d,hd,hu⟩ := common_denominator K (Set.range b ∪ Set.range u)
    ((Set.finite_range _).union (Set.finite_range _))
  let A := K.toSubalgebra.restrictScalars ℤ ⊓ integralAway d
  refine ⟨K,nf,d,hd,?_⟩
  intro i g
  change tr (B i * ρ g) ∈ A
  have hg : g ∈ Submonoid.closure S := gen.symm ▸ Submonoid.mem_top g
  induction hg using Submonoid.closure_induction_left generalizing i with
  | one =>
    rw [map_one,mul_one]
    exact ⟨(b i).property,hu (b i) (.inl ⟨i,rfl⟩)⟩
  | mul_left x hx y _ ih =>
    rw [map_mul ρ,← mul_assoc,Function.comp_apply,← map_mul,hc i ⟨x,hx⟩,Finset.sum_mul,map_sum]
    apply A.sum_mem
    intro j _
    rw [Algebra.smul_mul_assoc,map_smul,smul_eq_mul]
    let t := (i, (⟨x,hx⟩ : S), j)
    exact A.mul_mem ⟨(u t).property,hu (u t) (.inr ⟨t,rfl⟩)⟩ (ih j)

theorem translated_character_field [Group.FG G]
    (span : Submodule.span ℂ (Set.range B) = Submodule.span ℂ (Set.range ρ))
    (li : LinearIndependent ℂ B) (int : ∀ g, IsIntegral ℤ (tr (ρ g))) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∀ i g, tr (B i * ρ g) ∈ K := by
  obtain ⟨K,nf,_,_,h⟩ := translated_denominators ρ s span li
    (fun g => ((int g).tower_top (A := ℚ)).isAlgebraic)
  exact ⟨K,nf,fun i g => (h i g).1⟩

/-- The entire character is integral away from a single integer in a single field. -/
theorem character_denominators [Group.FG G] (alg : ∀ g, IsAlgebraic ℚ (tr (ρ g))) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∃ d : ℕ, 0 < d ∧
      ∀ g, tr (ρ g) ∈ K ∧ tr (ρ g) ∈ integralAway d := by
  obtain ⟨J,a,_,span,li⟩ := exists_linearIndependent' ℂ ρ
  let := li.finite
  let := Fintype.ofFinite J
  obtain ⟨K,nf,d,hd,h⟩ := translated_denominators ρ a span li alg
  refine ⟨K,nf,d,hd,fun g => ?_⟩
  cases isEmpty_or_nonempty J with
  | inr ne =>
    obtain ⟨i⟩ := ne
    simpa only [Function.comp_apply,← map_mul,mul_inv_cancel_left] using h i ((a i)⁻¹*g)
  | inl empty =>
    have e := trace_basis_separates ρ a span (X := ρ g) (Submodule.subset_span
      (Set.mem_range_self g)) (fun i => isEmptyElim i)
    rw [e,map_zero]
    exact ⟨K.zero_mem,(integralAway d).zero_mem⟩

end CatLib.Frobenius.Constituent
