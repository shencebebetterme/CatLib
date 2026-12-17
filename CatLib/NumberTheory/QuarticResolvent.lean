/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:36:29 +08:00
-/
module

public import CatLib.NumberTheory.QuarticPairing
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.Tactic.ComputeDegree

/-! # The cubic resolvent of an irreducible abelian quartic

The three roots of the cubic resolvent are the pair-product sums of four
quartic roots. A transitive abelian permutation group preserves a pairing,
so one of these sums is rational. For a monic integral quartic it is an integer.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuarticResolvent
open Polynomial
open scoped Polynomial Classical
variable {R : Type*} [CommRing R]

/-- The signed elementary-symmetric coefficient convention for the quartic. -/
def quartic (a b c h : R) : R[X] := X^4-C a*X^3+C b*X^2-C c*X+C h

/-- The monic cubic whose roots are the three sums of complementary pair products. -/
def resolvent (a b c h : R) : R[X] :=
  X^3-C b*X^2+C (a*c-4*h)*X+C (4*b*h-a^2*h-c^2)

private theorem coefficients (a b c h : R) (i : ℕ) :
    (quartic a b c h).coeff i = (if i=4 then 1 else 0)-(if i=3 then a else 0)+
      (if i=2 then b else 0)-(if i=1 then c else 0)+(if i=0 then h else 0) := by
  simp only [quartic,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]

/-- Each pairing of the four roots supplies a root of the cubic resolvent. -/
theorem isRoot_pair_sum (a b c h x y z w : R)
    (fact : quartic a b c h = (X-C x)*(X-C y)*(X-C z)*(X-C w)) :
    (resolvent a b c h).IsRoot (x*y+z*w) := by
  have eq : quartic a b c h = quartic (x+y+z+w) (x*y+x*z+x*w+y*z+y*w+z*w)
      (x*y*z+x*y*w+x*z*w+y*z*w) (x*y*z*w) := by
    rw [fact]
    simp only [quartic,map_add,map_mul]
    ring
  have ea := congrArg (fun p : R[X] => p.coeff 3) eq
  have eb := congrArg (fun p : R[X] => p.coeff 2) eq
  have ec := congrArg (fun p : R[X] => p.coeff 1) eq
  have eh := congrArg (fun p : R[X] => p.coeff 0) eq
  norm_num [coefficients] at ea eb ec eh
  have ea' : a = x+y+z+w := by linear_combination -ea
  have ec' : c = x*y*z+x*y*w+x*z*w+y*z*w := by linear_combination -ec
  rw [ea',eb,ec',eh]
  simp only [Polynomial.IsRoot,resolvent,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
  ring

private theorem quartic_monic [Nontrivial R] (a b c h : R) : (quartic a b c h).Monic := by
  rw [show quartic a b c h=X^4+(0-C a*X^3+C b*X^2-C c*X+C h) by unfold quartic; ring]
  apply monic_X_pow_add
  compute_degree; norm_num

private theorem product_over_rootSet {p : ℚ[X]} (mon : p.Monic) (sep : p.Separable) :
    p.map (algebraMap ℚ ℂ) = ∏ z : p.rootSet ℂ, (X-C (z:ℂ)) := by
  let q := p.map (algebraMap ℚ ℂ)
  have roots : q.roots.Nodup := nodup_roots sep.map
  calc
    q = (q.roots.map (X-C ·)).prod := (IsAlgClosed.splits q).eq_prod_roots_of_monic (mon.map _)
    _ = ∏ z ∈ q.roots.toFinset, (X-C z) := by
      simp only [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr roots]
    _ = ∏ z : p.rootSet ℂ, (X-C (z:ℂ)) := Finset.prod_subtype _ (fun _ => Iff.rfl) _

/-- Numbering the roots of a split integral quartic, an integral
pair-product sum gives an integral root of its explicit cubic resolvent. -/
theorem integer_root_of_pair_sum (a b c h : ℤ) (x : Fin 4 → ℂ)
    (fact : (quartic a b c h).map (algebraMap ℤ ℂ) = ∏ i, (X-C (x i)))
    (e : Equiv.Perm (Fin 4)) (n : ℤ)
    (pair : (n : ℂ) = x (e 0)*x (e 1)+x (e 2)*x (e 3)) :
    (resolvent a b c h).IsRoot n := by
  have f := fact.trans (Equiv.prod_comp e (fun i => (X-C (x i)))).symm
  rw [Fin.prod_univ_four] at f
  have cast (k : ℤ) : algebraMap ℤ ℂ k = (k : ℂ) := by simp
  have hf : quartic (a:ℂ) (b:ℂ) (c:ℂ) (h:ℂ) =
      (X-C (x (e 0)))*(X-C (x (e 1)))*(X-C (x (e 2)))*(X-C (x (e 3))) := by
    simpa only [quartic,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,cast,mul_assoc] using f
  have root := isRoot_pair_sum _ _ _ _ _ _ _ _ hf
  rw [←pair] at root
  change (resolvent a b c h).eval n = 0
  change (resolvent (a:ℂ) (b:ℂ) (c:ℂ) (h:ℂ)).eval (n:ℂ) = 0 at root
  simp only [resolvent,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at root ⊢
  exact_mod_cast root

/-- The same integer-root test uses only a transitive commuting action
on four complex roots; a splitting field need not be supplied separately. -/
theorem exists_integer_root_of_root_action (a b c h : ℤ) (x : Fin 4 → ℂ)
    (fact : (quartic a b c h).map (algebraMap ℤ ℂ) = ∏ i, (X-C (x i)))
    (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4))
    (transitive : ∀ i j, ∃ σ, ρ σ i=j) (comm : ∀ σ τ, Commute (ρ σ) (ρ τ))
    (move : ∀ σ i, σ (x i) = x (ρ σ i)) :
    ∃ n : ℤ, (resolvent a b c h).IsRoot n := by
  have integral (i) : IsIntegral ℤ (x i) := by
    refine ⟨quartic a b c h,quartic_monic a b c h,?_⟩
    rw [eval₂_eq_eval_map,fact,eval_prod,Finset.prod_eq_zero_iff]
    exact ⟨i,Finset.mem_univ i,by simp⟩
  obtain ⟨π,_,⟨n,hn⟩,_⟩ := QuarticPairing.integral_pair_discriminants ρ transitive comm x integral move
  exact ⟨n,integer_root_of_pair_sum a b c h x fact π n hn⟩

/-- The cubic resolvent of a monic irreducible integer quartic with abelian
splitting field has an integer root. Irreducibility is taken over the rationals. -/
theorem exists_integer_root_of_abelian (a b c h : ℤ)
    (irr : Irreducible ((quartic a b c h).map (algebraMap ℤ ℚ)))
    (abelian : IsAbelianGalois ℚ ((quartic a b c h).map (algebraMap ℤ ℚ)).SplittingField) :
    ∃ n : ℤ, (resolvent a b c h).IsRoot n := by
  let p := (quartic a b c h).map (algebraMap ℤ ℚ)
  have mon : p.Monic := (quartic_monic a b c h).map _
  let : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have deg : p.natDegree = 4 := by
    dsimp only [p]; rw [natDegree_map_eq_of_injective (Int.cast_injective (α:=ℚ))]; unfold quartic; compute_degree!
  have card : Fintype.card (p.rootSet ℂ) = 4 :=
    (card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits _)).trans deg
  let e : Fin 4 ≃ p.rootSet ℂ := (Fintype.equivOfCardEq (card.trans (Fintype.card_fin 4).symm)).symm
  let x (i : Fin 4) : ℂ := e i
  let ρ := e.symm.permCongrHom.toMonoidHom.comp (Gal.galActionHom p ℂ)
  have act (g : p.Gal) (i : Fin 4) : e (ρ g i) = g • e i := e.apply_symm_apply _
  let := Gal.galAction_isPretransitive p ℂ irr
  have trans (i j : Fin 4) : ∃ g, ρ g i = j := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq p.Gal (e i) (e j)
    exact ⟨g,e.injective ((act g i).trans hg)⟩
  have comm (g t : p.Gal) : Commute (ρ g) (ρ t) := by
    apply Commute.map _ ρ
    exact abelian.is_comm.comm g t
  obtain ⟨π,_,odd,pattern⟩ := QuarticPairing.exists_pair_pattern ρ trans comm
  have tower : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := Subsingleton.elim _ _
  have integral (i) : IsIntegral ℤ (x i) := by
    refine ⟨quartic a b c h,quartic_monic a b c h,?_⟩
    have hr := (Polynomial.mem_rootSet.mp (e i).property).2
    simpa only [p,Polynomial.aeval_def,eval₂_eq_eval_map,Polynomial.map_map,tower,x] using hr
  let z := x (π 0)*x (π 1)+x (π 2)*x (π 3)
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ z=z := by
    let g := Gal.restrict p ℂ σ
    have move (i : Fin 4) : σ (x i) = x (ρ g i) :=
      (Gal.galActionHom_restrict p ℂ σ (e i)).symm.trans
        (congrArg Subtype.val (act g i)).symm
    exact (QuarticPairing.pair_invariants x π (ρ g) odd (pattern g) σ.toRingHom move).1
  obtain ⟨n,hn⟩ := integer_of_fixed_complex (((integral _).mul (integral _)).add
    ((integral _).mul (integral _))) fixed
  have fact := (product_over_rootSet mon irr.separable).trans (e.prod_comp (fun z => X-C (z:ℂ))).symm
  have eq : (quartic a b c h).map (algebraMap ℤ ℂ) = ∏ i, (X-C (x i)) := by
    simpa only [p,x,Polynomial.map_map,tower] using fact
  exact ⟨n,integer_root_of_pair_sum a b c h x eq π n hn⟩

/-- For an irreducible quartic it suffices to exhibit one root in an abelian
extension of the rationals. Normality puts its entire splitting field there. -/
theorem exists_integer_root_of_root_in_abelian_field {K : Type*} [Field K] [Algebra ℚ K]
    [IsAbelianGalois ℚ K] (a b c h : ℤ)
    (irr : Irreducible ((quartic a b c h).map (algebraMap ℤ ℚ)))
    (x : K) (root : aeval x (quartic a b c h) = 0) :
    ∃ n : ℤ, (resolvent a b c h).IsRoot n := by
  let p := (quartic a b c h).map (algebraMap ℤ ℚ)
  have hr : aeval x p = 0 := by simpa only [p,aeval_map_algebraMap] using root
  have minp : p = minpoly ℚ x := minpoly.eq_of_irreducible_of_monic irr hr ((quartic_monic a b c h).map _)
  have sp : (p.map (algebraMap ℚ K)).Splits := minp ▸ Normal.splits inferInstance x
  exact exists_integer_root_of_abelian a b c h irr
    (IsAbelianGalois.of_algHom (IsSplittingField.lift p.SplittingField p sp))

end CatLib.QuarticResolvent
