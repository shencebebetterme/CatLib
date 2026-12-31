/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:20:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.SmallResidues

/-! # The reduced character of a residue annihilator is unramified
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

def SumRelation (ℓ : ℕ) (D : Set B) (a : I → B) (t : B) : Prop :=
  ∀ d : ModCharacter ℓ D, d.val t + ∑ i, d.val (a i) = 0

/-- Apply one local coboundary at a time. The sum of the scalar residues
shows that the normalized difference vanishes there after reduction. -/
theorem FreeAt.local_defect (h : FreeAt ℓ D (Sum.elim a x))
    (sum : SumRelation ℓ D a t)
    (c : PlaceContinuous κ.toRingHom α) (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) (R : Reduction κ)
    (u : IntegralDefect κ α f) {e : V} (he : ‖vκ e‖ ≤ 1)
    (kill : ∀ z ∈ localCocycles κ.toRingHom α (D ∪ range a), f (eval t z) = 0)
    (i : I) : R.val (defect α f (a i) e) = 0 := by
  let v : I ⊕ J → V := fun j => if j = Sum.inl i then α (a i) e - e else 0
  obtain ⟨y,m,q⟩ := h.assign c triv v
  have k (j : I) : eval (a j) y = v (Sum.inl j) := q (Sum.inl j)
  have l : y ∈ localCocycles κ.toRingHom α (D ∪ range a) := by
    rintro g (hg|⟨j,rfl⟩)
    · exact exact_of_zero (m _ hg)
    by_cases u : j = i
    · subst j
      exact ⟨e,by rw [k]; simp [v]⟩
    exact exact_of_zero (by rw [k]; simp [v,u])
  obtain ⟨d,w⟩ := h.small_character triv small R u m (by
    intro j
    rw [q]
    unfold v
    split
    · exact (small _).move he
    simp) (by
    intro j
    rw [q]
    unfold v
    split
    · rw [map_sub]
      exact u.bound _ he
    simp)
  have b := sum d
  rw [w,kill y l,R.zero,zero_add,Finset.sum_eq_single i] at b
  · rw [w,k] at b
    simpa only [v,ite_eq_left rfl,map_sub,defect_apply] using b
  · intro j _ ne
    rw [w,k]
    simp [v,ne,R.zero]
  simp


omit [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]
  [Fintype I] [Finite J] [Fact ℓ.Prime] in
theorem FreeAt.remove_generators (h : FreeAt ℓ D (Sum.elim a x)) :
    FreeAt ℓ (D ∪ range a) x := by
  intro F _ _ p y
  obtain ⟨u,⟨o,d,e⟩,uniq⟩ := h F p (Sum.elim (fun _ => 1) y)
  refine ⟨u,⟨o,?_,fun i => e (.inr i)⟩,?_⟩
  · rintro g (m|⟨i,rfl⟩)
    · exact d _ m
    exact e (.inl i)
  rintro v ⟨k,w,m⟩
  apply uniq
  exact ⟨k,fun _ b => w _ (.inl b),Sum.rec (fun i => w _ (.inr (mem_range_self i))) m⟩

end CatLib.Frobenius.External.Companion
