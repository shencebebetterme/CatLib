/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:37:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.GenericTraces

/-! # Finiteness of quasi-unipotent parabolically rigid characters

An infinite set of distinct characters would contain a countably infinite subfamily, hence an infinite subfamily with a common coefficient domain. The generic point forces those characters to coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 790000

open Axes Module Growth.Torus groupCohomology External Filter
variable {G D J : Type} [Group G] [Group.FG G] [Fintype D] [DecidableEq D] {S : Set G}

namespace GenericPoint
open External.CharacterFamily
variable {A : Subalgebra ℂ (J → ℂ)} {R : J → Representation ℂ G (D → ℂ)}
    (hm : ∀ g i j, (fun t => LinearMap.toMatrix (Pi.basisFun ℂ D) (Pi.basisFun ℂ D) (R t g) i j) ∈ A)

def family : MRep G D A where
  toFun g := Matrix.of (entry hm g)
  map_one' := by
    apply ext
    intro t
    rw [map_one]
    apply Matrix.ext
    intro i j
    change LinearMap.toMatrix (Pi.basisFun ℂ D) (Pi.basisFun ℂ D) (R t 1) i j = _
    rw [map_one,LinearMap.toMatrix_one]
  map_mul' g h := Matrix.ext fun i j => entry_mul hm g h i j

omit [Group.FG G] in
theorem specialize_family (t : J) : scalar (specialize A t) (family hm) = matrices (R t) := by
  refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
  change LinearMap.toMatrix (Pi.basisFun ℂ D) (Pi.basisFun ℂ D) (R t g) i j = _
  rw [LinearMap.toMatrix_eq_toMatrix']
  rfl

theorem finite_range [Finite S] (ρ : J → Representation ℂ G (D → ℂ))
    (rig : ∀ t, Parabolic S (Rep.of ((ρ t).linHom (ρ t))))
    (pow : ∀ g ∈ S, ∃ r : ℕ, 0 < r ∧ ∀ t, IsNilpotent (ρ t (g ^ r) - 1)) :
    (Set.range fun t g => LinearMap.trace ℂ (D → ℂ) (ρ t g)).Finite := by
  let χ (t : J) (g : G) := LinearMap.trace ℂ (D → ℂ) (ρ t g)
  let I := Set.range χ
  by_contra hi
  have := (show I.Infinite from hi).to_subtype
  let a := Infinite.natEmbedding (↥I)
  choose f hf using (fun t : ℕ => (a t).property)
  let b := Pi.basisFun ℂ D
  obtain ⟨C,hC,mem⟩ := coordinates b (fun t => ρ (f t))
  obtain ⟨s,hs,B,_,dom,h⟩ := domain_subfamily C hC
  have := hs.to_subtype
  let P : MRep G D B := family (R := fun t : s => ρ (f t.val)) (fun g i j => h _ (mem g i j))
  have e (t : s) : scalar (specialize B t) P = matrices (ρ (f t.val)) :=
    specialize_family (R := fun t : s => ρ (f t.val)) _ t
  obtain ⟨u,v,ne⟩ := exists_pair_ne (↥s)
  apply ne
  apply Subtype.ext
  apply a.injective
  apply Subtype.ext
  rw [← hf u.val,← hf v.val]
  funext g
  obtain ⟨c,hc⟩ := traces P (S := S) (by
    intro t
    rw [e,linear_matrices]
    exact rig _) (by
      intro x hx
      obtain ⟨r,hr,p⟩ := pow x hx
      exact ⟨r,hr,fun t => by rw [e,linear_matrices]; exact p _⟩) g
  simp only [e,trace_matrices] at hc
  exact (hc u).trans (hc v).symm

end GenericPoint

end CatLib.Frobenius.Deformation
