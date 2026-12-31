/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:50:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DualReduction
public import CatLib.FusionCategory.Frobenius.CocycleCongruence

/-! # Residues span the annihilator of the invariants

Lift the character paired with a given difference to a vector
cocycle. Subtract an additive character matching its scalar
projection on the generators. The difference is integral, and its
reduction gives a primitive of the cup product. Its residue is
nonzero by the cyclic cover calculation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open IsUltrametricDist Set

variable {B J V : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B]
  [AddCommGroup V] [Module ℂ V] {D : Set B} {x : J → B}
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}
variable [FiniteDimensional ℂ V] {t : B} {f : Dual ℂ V}
local notation "vκ" => vectorPlace V κ

theorem FreeAt.scalar_lift_on [Finite J] (h : FreeAt ℓ D x) {M : Set B}
    (inclusions : D ⊆ M ∧ M ⊆ D ∪ Set.range x) (rel : CyclicRelation ℓ M t)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (v : J → ℂ)
    (van : ∀ i, x i ∈ M → x i ∉ D → v i = 0) :
    ∃ ψ : B → ℂ, Continuous (fun g => κ (ψ g)) ∧ (∀ g b, ψ (g*b) = ψ g + ψ b) ∧
      (∀ g ∈ D ∪ otherPrimes B ℓ, ∀ b : B, ψ (b*g*b⁻¹) = 0) ∧
      (∀ i, ψ (x i) = v i) ∧ ψ t = 0 := by
  let τ := Representation.trivial ℂ B ℂ
  have c : PlaceContinuous κ.toRingHom τ := .const 1
  have k : ∀ g ∈ D ∪ otherPrimes B ℓ, τ g = 1 := fun _ _ => rfl
  obtain ⟨z,m,e⟩ := h.assign c k v
  have a (g b : B) : eval (g*b) z = eval g z + eval b z := by
    rw [law,add_comm]
    rfl
  have u := adicCocycles.continuous z
  exact ⟨fun g => eval g z,u LinearMap.id,a,relations_vanish k m,e,rel.scalar κ _ u a (by
    intro g hg
    rcases inclusions.2 hg with h | ⟨i,rfl⟩
    · exact m _ h
    by_cases u : x i ∈ D
    · exact m _ u
    exact (e _).trans (van _ hg u))⟩

theorem FreeAt.scalar_lift [Finite J] (h : FreeAt ℓ D x) (rel : CyclicRelation ℓ D t)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (v : J → ℂ) :
    ∃ ψ : B → ℂ, Continuous (fun g => κ (ψ g)) ∧ (∀ g b, ψ (g*b) = ψ g + ψ b) ∧
      (∀ g ∈ D ∪ otherPrimes B ℓ, ∀ b : B, ψ (b*g*b⁻¹) = 0) ∧
      (∀ i, ψ (x i) = v i) ∧ ψ t = 0 :=
  h.scalar_lift_on ⟨Subset.rfl,subset_union_left⟩ rel κ v (fun _ m n => (n m).elim)

theorem FreeAt.primitive_on [Finite J] (h : FreeAt ℓ D x) {M : Set B}
    (inclusions : D ⊆ M ∧ M ⊆ D ∪ Set.range x) (rel : CyclicRelation ℓ M t)
    (c : PlaceContinuous κ.toRingHom α) (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) (R : Reduction κ)
    (u : IntegralDefect κ α f) {e : V} (he : ‖vκ e‖ ≤ 1)
    (a : ModCharacter ℓ M) (kill : ∀ v ∈ residuesAt κ.toRingHom α M t, f v = 0) :
    ∃ w : B → ZMod ℓ, IsLocallyConstant w ∧ (∀ g ∈ M, w g = 0) ∧
      (∀ g b, w (g*b) = w g + w b + R.val (defect α f g e) * a.val b) ∧ w t = 0 := by
  obtain ⟨y,m,q⟩ := h.assign c triv (fun i => (a.val (x i)).val • e)
  have marked : y ∈ vanishing κ.toRingHom α M := by
    intro g hg
    rcases inclusions.2 hg with h | ⟨i,rfl⟩
    · exact m _ h
    rw [q,a.kill _ hg]
    simp
  obtain ⟨ψ,p,add,zero,eq,endval⟩ := h.scalar_lift_on inclusions rel κ
    (fun i => f (eval (x i) y)) (fun i hi _ => by rw [marked _ hi,map_zero])
  let w (g : B) := f (eval g y) - ψ g
  have wc : Continuous fun g => κ (w g) := by
    simp only [w,map_sub]
    exact ((adicCocycles.continuous y) f).sub p
  have wm (g b : B) : w (g*b) = w g + w b + defect α f g (eval b y) := by
    unfold w
    rw [law,add,defect_apply,map_add]
    abel
  have ys := h.congruent triv small he ⟨a.val,a.lc,a.mul,fun g u => a.kill g (inclusions.1 u)⟩ m q
  have yi (b : B) : ‖vκ (eval b y)‖ ≤ 1 := by
    rw [← sub_add_cancel (eval b y) ((a.val b).val • e),map_add]
    exact (norm_add_le_max _ _).trans (max_le (ys b).le (nsmul_bound he _))
  have wi (g : B) : ‖κ (w g)‖ ≤ 1 := by
    refine h.mul_induction (C := fun g => ‖κ (w g)‖ ≤ 1)
      (isClosed_le wc.norm continuous_const) ?_ ?_ ?_ ?_ g
    · have z : ψ 1 = 0 := add_left_cancel ((add 1 1).symm.trans (by rw [one_mul,add_zero]))
      unfold w
      rw [eval_one,z]
      simp
    · intro g b l r
      rw [wm,map_add,map_add]
      exact (norm_add_le_max _ _).trans (max_le
        ((norm_add_le_max _ _).trans (max_le l r)) (u.bound _ (yi b)))
    · intro b hb k
      unfold w
      rw [zero b hb k,relations_vanish triv m b hb k]
      simp
    · intro i
      unfold w
      rw [eq]
      simp
  refine ⟨fun g => R.val (w g),R.lc wc wi,?_,?_,?_⟩
  all_goals dsimp only
  · intro g hg
    have z : ψ g = 0 := by
      rcases inclusions.2 hg with h | ⟨i,rfl⟩
      · simpa using zero g (.inl h) 1
      rw [eq,marked _ hg,map_zero]
    unfold w
    rw [marked g hg,z,map_zero,sub_zero,R.zero]
  · intro g b
    have le : ‖κ (w g + w b)‖ ≤ 1 := by
      rw [map_add]
      exact (norm_add_le_max _ _).trans (max_le (wi g) (wi b))
    have r : ‖κ (defect α f g ((a.val b).val • e))‖ ≤ 1 := u.bound _ (nsmul_bound he _)
    have d := R.close r (a := defect α f g (eval b y))
      (by rw [← map_sub]; exact u.small _ (ys b))
    rw [wm,R.add le (u.bound _ (yi _)),R.add (wi g) (wi b),d,map_nsmul,
      R.nsmul (u.bound _ he),ZMod.natCast_zmod_val,mul_comm (a.val b)]
  unfold w
  rw [kill _ ⟨y,marked,rfl⟩,endval,sub_zero,R.zero]

theorem FreeAt.primitive [Finite J] (h : FreeAt ℓ D x) (rel : CyclicRelation ℓ D t)
    (c : PlaceContinuous κ.toRingHom α) (triv : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) (R : Reduction κ)
    (u : IntegralDefect κ α f) {e : V} (he : ‖vκ e‖ ≤ 1)
    (a : ModCharacter ℓ D) (kill : ∀ v ∈ residuesAt κ.toRingHom α D t, f v = 0) :
    ∃ w : B → ZMod ℓ, IsLocallyConstant w ∧ (∀ g ∈ D, w g = 0) ∧
      (∀ g b, w (g*b) = w g + w b + R.val (defect α f g e) * a.val b) ∧ w t = 0 :=
  h.primitive_on ⟨Subset.rfl,subset_union_left⟩ rel c triv small R u he a kill

/-- For representations sufficiently close to the identity, the
one-puncture residue criterion follows from finite-group data. -/
theorem FreeAt.residue_span [Finite J] (h : FreeAt ℓ D x)
    (rel : CyclicRelation ℓ D t) (cover : CoverResidues ℓ D t)
    (c : PlaceContinuous κ.toRingHom α) (triv : ∀ g ∈ D, α g = 1)
    (small : ∀ g, nearOne (matrixPlace V κ (α g))) :
    ResidueSpan κ.toRingHom α D t := by
  intro f kill g v
  by_contra ne
  obtain ⟨r,b,e,u,he,p⟩ := normalize_defect c ne
  obtain ⟨R⟩ := exists_reduction κ
  obtain ⟨d,q⟩ := u.reduce c triv small R he
  obtain ⟨a,test⟩ := cover.detects rel d b (by rw [q,p,R.one])
  have k : ∀ g ∈ D ∪ otherPrimes B ℓ, α g = 1 :=
    fun g m => m.elim (triv g) (kills_other_primes c small g)
  obtain ⟨w,wc,wz,wm,wt⟩ := h.primitive rel c k small R u he a
    (fun v hv => by rw [LinearMap.smul_apply,kill v hv,smul_zero])
  exact test w wc wz (fun g b => by rw [q,wm]) wt

end CatLib.Frobenius.External.Companion
