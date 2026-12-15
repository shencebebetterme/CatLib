module

public import CatLib.FusionCategory.Frobenius.SpanningLattice
public import CatLib.NumberTheory.TraceLattice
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

theorem translated_character_field [Group.FG G]
    (span : Submodule.span ℂ (Set.range B) = Submodule.span ℂ (Set.range ρ))
    (li : LinearIndependent ℂ B) (int : ∀ g, IsIntegral ℤ (tr (ρ g))) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ ∀ i g, tr (B i * ρ g) ∈ K := by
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
    exact (int g).tower_top)
  have mem (g) (h : g ∈ t) : tr (ρ g) ∈ K :=
    IntermediateField.subset_adjoin _ _ ⟨g,h,rfl⟩
  have entry (i j) : tr (B i * B j) ∈ K := by
    simpa only [Function.comp_apply,map_mul] using mem (s i * s j) (.inl (.inr ⟨(i,j),rfl⟩))
  refine ⟨K,{ to_finiteDimensional := fd },?_⟩
  intro i g
  have hg : g ∈ Submonoid.closure S := gen.symm ▸ Submonoid.mem_top g
  induction hg using Submonoid.closure_induction_left generalizing i with
  | one =>
    rw [map_one,mul_one]
    exact mem (s i) (.inl (.inl ⟨i,rfl⟩))
  | mul_left x hx y _ ih =>
    have test (j) : tr (B j * ρ (s i * x)) ∈ K := by
      rw [Function.comp_apply,← map_mul]
      exact mem _ (.inr ⟨(j,i,⟨x,hx⟩),rfl⟩)
    obtain ⟨c,e⟩ := solve ρ s K span li entry _ (Submodule.subset_span
      (Set.mem_range_self (s i * x))) test
    rw [map_mul ρ,← mul_assoc,Function.comp_apply,← map_mul,e,Finset.sum_mul,map_sum]
    apply K.sum_mem
    intro j _
    rw [Algebra.smul_mul_assoc,map_smul,smul_eq_mul]
    exact K.mul_mem (c j).property (ih j)

end CatLib.Frobenius.Constituent
