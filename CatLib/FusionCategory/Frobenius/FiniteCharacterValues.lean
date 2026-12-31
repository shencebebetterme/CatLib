/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:34:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteRigidCharacters
public import CatLib.FusionCategory.Frobenius.PowerCharacters

/-! # Finite trace values and character families in fixed dimension -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open External

theorem finite_function_constant {J : Type} {A : Subalgebra ℂ (J → ℂ)} [IsDomain A]
    (f : A) (h : (Set.range f.val).Finite) : ∃ c : ℂ, ∀ i, f.val i = c := by
  let z (a : ℂ) := f - algebraMap ℂ A a
  have t : ∏ a ∈ h.toFinset, z a = 0 := by
    apply Subtype.ext
    change A.val (∏ a ∈ h.toFinset, z a) = _
    rw [map_prod]
    funext i
    rw [Finset.prod_apply]
    refine Finset.prod_eq_zero (i := f.val i) ?_ ?_
    · exact h.mem_toFinset.mpr (Set.mem_range_self i)
    exact sub_self (f.val i)
  obtain ⟨a,_,b⟩ := Finset.prod_eq_zero_iff.mp t
  have e : f = algebraMap ℂ A a := sub_eq_zero.mp b
  exact ⟨a,fun i => congrArg (fun x : A => x.val i) e⟩

open CharacterFamily

/-- If infinitely many characters of one fixed dimension occur, some
single group element already takes infinitely many trace values. -/
theorem finite_of_values {G J V : Type} [Group G] [Group.FG G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : J → Representation ℂ G V)
    (h : ∀ g, (Set.range fun j => character (ρ j) g).Finite) :
    (Set.range fun j => character (ρ j)).Finite := by
  classical
  let χ (t : J) (g : G) := LinearMap.trace ℂ V (ρ t g)
  let I := Set.range χ
  by_contra hinf
  have hi : I.Infinite := hinf
  have := hi.to_subtype
  choose f hf using (fun c : I => c.property)
  let b := finBasis ℂ V
  obtain ⟨A,hA,mem⟩ := coordinates b (fun c : I => ρ (f c))
  obtain ⟨s,hs,B,hB,dom,k⟩ := domain_subfamily A hA
  have := hs.to_subtype
  obtain ⟨u,v,ne⟩ := exists_pair_ne (↥s)
  apply ne
  apply Subtype.ext
  apply Subtype.ext
  rw [← hf u.val,← hf v.val]
  funext g
  let a := CharacterFamily.trace (b := b) (ρ := fun t : s => ρ (f t.val))
    (A := B) (fun x i j => k _ (mem x i j)) g
  have l (t : s) : (a.val t) = character (ρ (f t.val)) g :=
    CharacterFamily.trace_apply _ _ _
  have m : (Set.range a.val).Finite := (h g).subset (by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,(l t).symm⟩)
  obtain ⟨c,hc⟩ := finite_function_constant a m
  exact ((l u).symm.trans (hc u)).trans ((l v).symm.trans (hc v)).symm

theorem finite_sums (S : Set ℂ) (s : S.Finite) (d : ℕ) :
    {z : ℂ | ∃ v : Multiset ℂ, v.card ≤ d ∧ (∀ a ∈ v, a ∈ S) ∧ v.sum = z}.Finite := by
  induction d with
  | zero =>
    apply (Set.finite_singleton 0).subset
    rintro _ ⟨v,h,_,rfl⟩
    simp [(Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h))]
  | succ d ih =>
    apply ((s.image2 (· + ·) ih).insert 0).subset
    rintro _ ⟨v,h,k,rfl⟩
    induction v using Multiset.induction_on with
    | empty => simp
    | cons a v =>
      rw [Multiset.sum_cons]
      rw [Multiset.card_cons] at h
      exact .inr ⟨a,k a (by simp),v.sum,⟨v,by omega,
        fun x m => k x (Multiset.mem_cons_of_mem m),rfl⟩,rfl⟩

theorem finite_traces {J V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (a : J → End ℂ V)
    {S : Set ℂ} (s : S.Finite) (e : ∀ i x, (a i).HasEigenvalue x → x ∈ S) :
    (Set.range fun i => LinearMap.trace ℂ V (a i)).Finite := by
  apply (finite_sums S s (finrank ℂ V)).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨(a i).charpoly.roots,?_,?_,(End.trace_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits (a i).charpoly)).symm⟩
  · rw [← LinearMap.charpoly_natDegree (a i)]
    exact Polynomial.card_roots' _
  intro x m
  exact e i x ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp m))

end Association

end CatLib.Frobenius.Growth
