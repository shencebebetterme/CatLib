import CatLib.TQFT.Monodromy

/-! # Holonomies on a mapping-torus group -/

open CatLib.TQFT.FiniteGauge Multiplicative SemidirectProduct
attribute [local instance] conjugation

variable {Γ : Type*} [Group Γ] (G : Type*) [Group G] (e : MulAut Γ)

example (f : monodromyGroup e →* G) (a : Γ) :
    f (inr (ofAdd 1)) * f (inl a) * (f (inr (ofAdd 1)))⁻¹ = f (inl (e a)) :=
  DFunLike.congr_fun (monodromyHolonomy G e f).property a

example (ρ : Γ →* G) (g : G) (h : g • ρ = ρ.comp e.toMonoidHom) (a : Γ) :
    (monodromyHolonomy G e).symm ⟨(ρ,g),h⟩ ⟨a, ofAdd (-1)⟩ = ρ a * g⁻¹ := by
  rw [monodromyHolonomy_symm_apply, zpow_neg_one]

example (ρ : Γ →* G) (g : G) (h : ∀ a, Commute g (ρ a)) :
    ∃ f : monodromyGroup (1 : MulAut Γ) →* G,
      f.comp inl = ρ ∧ f (inr (ofAdd 1)) = g := by
  let E := monodromyHolonomy G (1 : MulAut Γ)
  have hj : g • ρ = ρ.comp (1 : MulAut Γ).toMonoidHom := (fixes_iff Γ G g ρ).mpr h
  obtain ⟨f, hf⟩ := E.surjective ⟨(ρ, g), hj⟩
  exact ⟨f, congrArg (fun p => p.val.1) hf, congrArg (fun p => p.val.2) hf⟩

example [Finite G] (a : Γ) :
    partition (monodromyGroup (MulAut.conj a * e)) G = partition (monodromyGroup e) G :=
  partition_monodromy_inner G e a

example (a x : Γ) : changeStableLetter e a (inl x) = inl x :=
  stableLetterMap_inl a rfl x

#print axioms monodromyHom_ext
#print axioms stableLetter_relation
#print axioms stableLetterMap
#print axioms stableLetterMap_inl
#print axioms stableLetterMap_inr
#print axioms stableLetterMap_leftInverse
#print axioms changeStableLetter
#print axioms partition_monodromy_inner
#print axioms intertwine_zpow
#print axioms monodromyGroup
#print axioms monodromy_compatibility
#print axioms monodromyHolonomy
#print axioms monodromyHolonomy_fst
#print axioms monodromyHolonomy_snd
#print axioms monodromyHolonomy_symm_apply
