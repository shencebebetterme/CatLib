/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:53:27 +08:00
-/
import integrations.gln.Interpolation
import CatLib.FusionCategory.Frobenius.AffineInterpolation
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.GenusZero
import AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

/-! # Punctures on a polynomial curve

Omit the point at infinity and exactly the primes dividing the
pullback of the excluded polynomial. The degree of the squarefree
part controls all finite punctures. Repeated factors cost nothing
extra. We use the genus and place conventions of gln.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Line
open External.Companion Polynomial IsDedekindDomain
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical

variable {k E : Type} [Field k] [Field E] [Algebra k E]
  {D : k[X]} (h : D ≠ 0)

abbrev Pr (k : Type) [Field k] := HeightOneSpectrum k[X]
abbrev Place (k : Type) [Field k] := B.HPlace k (RatFunc k)

def primes : Finset (Pr k) :=
  (Ideal.finite_factors (I := Ideal.span {D}) (mt Ideal.span_singleton_eq_bot.mp h)).toFinset

theorem mem_primes (u : Pr k) : u ∈ primes h ↔ D ∈ u.asIdeal := by
  rw [primes,Set.Finite.mem_toFinset,Set.mem_ofPred,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

theorem prime_sum : ∑ u ∈ primes h, (gn u).natDegree ≤ D.natDegree := by
  rw [← natDegree_prod _ _ (fun u _ => primeGenerator_ne_zero u)]
  apply natDegree_le_of_dvd _ h
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ ne
    apply (Ideal.isCoprime_span_singleton_iff _ _).mp
    rw [span_primeGenerator_eq_asIdeal,span_primeGenerator_eq_asIdeal]
    exact Ideal.isCoprime_of_isMaximal (mt HeightOneSpectrum.ext ne)
  intro i hi
  rw [← Ideal.mem_span_singleton,span_primeGenerator_eq_asIdeal]
  exact (mem_primes h i).mp hi

def cut : Finset (Place k) :=
  insert (pl none) ((primes h).image fun u => pl (some u))

theorem infinity : pl none ∈ cut h := Finset.mem_insert_self _ _

theorem finite_cut (u : Pr k) : pl (some u) ∈ cut h ↔ D ∈ u.asIdeal := by
  rw [cut,Finset.mem_insert,Finset.mem_image,← mem_primes h]
  constructor
  · rintro (e|⟨v,hv,e⟩)
    · cases projectiveLinePlace_inj e
    exact Option.some.inj (projectiveLinePlace_inj e) ▸ hv
  intro hu
  exact Or.inr ⟨u,hu,rfl⟩

theorem good_place {v : Place k} (m : v ∉ cut h) :
    ∃ u : Pr k, v = pl (some u) ∧ D ∉ u.asIdeal := by
  obtain ⟨_|u,rfl⟩ := pl_surjective₃ v
  · exact (m (infinity h)).elim
  exact ⟨u,rfl,mt (finite_cut h _).mpr m⟩

theorem degree : ∑ v ∈ cut h, v.deg ≤ 1 + D.natDegree := by
  have ne : pl none ∉ (primes h).image (fun u => pl (some u)) := by
    rw [Finset.mem_image]
    rintro ⟨u,_,e⟩
    cases projectiveLinePlace_inj e
  rw [cut,Finset.sum_insert ne,deg_none,Finset.sum_image]
  · simp only [deg_some]
    exact Nat.add_le_add_left (prime_sum h) _
  intro i _ j _ e
  exact Option.some.inj (projectiveLinePlace_inj e)

theorem complexity {g : ℤ} (hg : B.IsGenus k (RatFunc k) g) :
    2*g - 2 + (∑ v ∈ cut h, (v.deg : ℤ)) ≤ D.natDegree := by
  obtain ⟨a,ha⟩ := hg.2
  have z := (RatFuncGenusZero.isGenus (k := k)).1 a |>.2
  have l : (∑ v ∈ cut h, (v.deg : ℤ)) ≤ 1 + (D.natDegree : ℤ) := by
    exact_mod_cast degree h
  omega

/-- The prime of the parameter at which to interpolate a point. -/
def node (P : PowerBasis k E) : Pr k :=
  ⟨Ideal.span {minpoly k P.gen},
    (PrincipalIdealRing.isMaximal_of_irreducible
      (minpoly.irreducible P.isIntegral_gen)).isPrime,
    mt Ideal.span_singleton_eq_bot.mp (minpoly.ne_zero P.isIntegral_gen)⟩

theorem node_degree (P : PowerBasis k E) : (pl (some (node P))).deg = P.dim := by
  rw [deg_some,← P.natDegree_minpoly]
  exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    (Ideal.span_singleton_eq_span_singleton.mp (span_primeGenerator_eq_asIdeal (node P))))

theorem mem_node (P : PowerBasis k E) : D ∈ (node P).asIdeal ↔ aeval P.gen D = 0 := by
  rw [node,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨f,rfl⟩
    rw [map_mul,minpoly.aeval,zero_mul]
  exact minpoly.dvd _ _

theorem node_good (P : PowerBasis k E) (v : aeval P.gen D ≠ 0) :
    pl (some (node P)) ∉ cut h := by
  rw [finite_cut,mem_node]
  exact v

end CatLib.Frobenius.Gln.Line
