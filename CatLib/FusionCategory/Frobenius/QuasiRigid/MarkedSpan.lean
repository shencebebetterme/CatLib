/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:21:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedDefects

/-! # Spanning residues under parabolic conditions
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
open IsUltrametricDist

variable {B J V : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]
  [AddCommGroup V] [Module ℂ V] {D : Set B} {x : J → B}
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}
variable [FiniteDimensional ℂ V] {t : B} {f : Dual ℂ V}
local notation "vκ" => vectorPlace V κ

variable {I : Type} [Fintype I] [Finite J] {a : I → B}

/-- All values left over at the last point span the annihilator of
the invariant functionals. -/
def LocalSpan {K : Type} [NormedField K] (κ : ℂ →+* K) (α : Representation ℂ B V) (D : Set B) (t : B) : Prop :=
  ∀ f : Dual ℂ V, (∀ z ∈ localCocycles κ α D, f (eval t z) = 0) →
    ∀ g v, f (α g v) = f v

theorem FreeAt.marked_span (h : FreeAt ℓ D (Sum.elim a x))
    (sum : SumRelation ℓ D a t) (rel : CyclicRelation ℓ (D ∪ Set.range a) t)
    (cover : CoverResidues ℓ (D ∪ Set.range a) t)
    (c : PlaceContinuous κ.toRingHom α) (triv : ∀ g ∈ D, α g = 1)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) :
    LocalSpan κ.toRingHom α (D ∪ Set.range a) t := by
  intro f kill g v
  by_contra ne
  obtain ⟨r,b,e,u,he,p⟩ := normalize_defect c ne
  obtain ⟨R⟩ := exists_reduction κ
  have k : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1 :=
    fun g m => m.elim (triv g) (kills_other_primes c small g)
  obtain ⟨d,q⟩ := u.reduce c triv small R he
  have marked (g) (m : g ∈ D ∪ Set.range a) : d.val g = 0 := by
    rcases m with v|⟨i,rfl⟩
    · exact d.kill _ v
    rw [q]
    exact h.local_defect sum c k small R u he
      (fun z m => by rw [LinearMap.smul_apply,kill z m,smul_zero]) i
  let d' : ModCharacter ℓ (D ∪ Set.range a) := ⟨d.val,d.lc,d.mul,marked⟩
  obtain ⟨w,test⟩ := cover.detects rel d' b (show d.val b = 1 by rw [q,p,R.one])
  have inc : D ∪ Set.range a ⊆ D ∪ Set.range (Sum.elim a x) := by
    rintro _ (m|⟨i,rfl⟩)
    · exact .inl m
    exact .inr ⟨.inl i,rfl⟩
  obtain ⟨z,lc,zero,mul,fin⟩ := h.primitive_on ⟨subset_union_left,inc⟩ rel c k small R u he w
    (by
      rintro _ ⟨y,m,rfl⟩
      rw [LinearMap.smul_apply,kill y (fun g h => exact_of_zero (m g h)),smul_zero])
  exact test z lc zero (fun g b => by dsimp [d']; rw [q,mul]) fin

end CatLib.Frobenius.External.Companion
