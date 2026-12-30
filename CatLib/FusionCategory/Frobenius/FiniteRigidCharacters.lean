/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:55:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterFamily

/-! # Finiteness of periodic rigid characters

Fix a finitely generated group, a dimension, and one positive exponent
per peripheral element. There are only finitely many trace functions of
parabolically rigid representations with those local powers trivial.
No finite presentation, irreducibility or determinant assumption is needed.

The proof works with a hypothetical infinite family of distinct characters.
On an infinite irreducible subfamily every trace has zero derivative, hence
is constant, a contradiction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {S : Set G}

namespace CharacterFamily
variable {J ι : Type} [Fintype ι] [DecidableEq ι]
  {b : Basis ι ℂ V} {ρ : J → Representation ℂ G V} {A : Subalgebra ℂ (J → ℂ)}

theorem trace_constant [IsDomain A] (fg : A.FG)
    (hm : ∀ g i j, (fun t => LinearMap.toMatrix b b (ρ t g) i j) ∈ A)
    (rig : ∀ t, Parabolic S (Rep.of ((ρ t).linHom (ρ t))))
    (pow : ∀ g ∈ S, ∃ r : ℕ, 0 < r ∧ ∀ t, ρ t (g^r) = 1)
    (g : G) : ∃ c : ℂ, ∀ t, LinearMap.trace ℂ V (ρ t g) = c := by
  have := A.fg_iff_finiteType.mp fg
  have vanish (d : Derivation ℤ A A) : d (trace hm g) = 0 := by
    apply Subtype.ext
    funext t
    rw [← variation_trace]
    apply Variation.trace_zero _ (rig t)
    intro a ha
    obtain ⟨r,hr,h⟩ := pow a ha
    exact ⟨r,hr,variation_vanish hm d t _ h⟩
  obtain ⟨c,hc⟩ := constant_of_derivations (k := ℂ) (trace hm g) (fun d _ => vanish d)
  exact ⟨c,fun t => (trace_apply hm g t).symm.trans
    (congrArg (fun a : A => a.val t) hc.symm)⟩

theorem finite_range [Group.FG G] (ρ : J → Representation ℂ G V)
    (rig : ∀ t, Parabolic S (Rep.of ((ρ t).linHom (ρ t))))
    (pow : ∀ g ∈ S, ∃ r : ℕ, 0 < r ∧ ∀ t, ρ t (g^r) = 1) :
    (Set.range fun t g => LinearMap.trace ℂ V (ρ t g)).Finite := by
  classical
  let χ (t : J) (g : G) := LinearMap.trace ℂ V (ρ t g)
  let I := Set.range χ
  by_contra hinf
  have hi : I.Infinite := hinf
  have := hi.to_subtype
  choose f hf using (fun c : I => c.property)
  let b := finBasis ℂ V
  obtain ⟨A,hA,mem⟩ := coordinates b (fun c : I => ρ (f c))
  obtain ⟨s,hs,B,hB,dom,h⟩ := domain_subfamily A hA
  have := hs.to_subtype
  obtain ⟨u,v,ne⟩ := exists_pair_ne (↥s)
  apply ne
  apply Subtype.ext
  apply Subtype.ext
  rw [← hf u.val,← hf v.val]
  funext g
  obtain ⟨c,hc⟩ := trace_constant (b := b) (ρ := fun t : s => ρ (f t.val))
    hB (fun a i j => h _ (mem a i j)) (fun t => rig _) (by
      intro a ha
      obtain ⟨r,hr,hh⟩ := pow a ha
      exact ⟨r,hr,fun _ => hh _⟩) g
  exact (hc u).trans (hc v).symm

end CharacterFamily

variable (V) in
/-- The character set for fixed local power relations. -/
def rigidCharacters (S : Set G) (r : G → ℕ) : Set (G → ℂ) :=
  {χ | ∃ ρ : Representation ℂ G V, Parabolic S (Rep.of (ρ.linHom ρ)) ∧
    (∀ g ∈ S, 0 < r g ∧ ρ (g ^ r g) = 1) ∧
    (fun g => LinearMap.trace ℂ V (ρ g)) = χ}

variable (V) in
theorem rigidCharacters_finite [Group.FG G] (S : Set G) (r : G → ℕ) :
    (rigidCharacters V S r).Finite := by
  classical
  by_cases he : (rigidCharacters V S r).Nonempty
  · let J := rigidCharacters V S r
    obtain ⟨c,hc⟩ := he
    choose ρ rig pow h using (fun t : J => t.property)
    have f := CharacterFamily.finite_range ρ rig fun g hg =>
      ⟨r g,(pow ⟨c,hc⟩ g hg).1,fun t => (pow t g hg).2⟩
    exact f.subset fun χ hχ => ⟨⟨χ,hχ⟩,h ⟨χ,hχ⟩⟩
  rw [Set.not_nonempty_iff_eq_empty.mp he]
  exact Set.finite_empty

end CatLib.Frobenius.External
