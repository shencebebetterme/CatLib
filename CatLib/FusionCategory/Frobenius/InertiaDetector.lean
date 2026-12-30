/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:09:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterRestriction
public import CatLib.FusionCategory.Frobenius.PlaceCoordinates

/-! # Detecting local triviality on a finite cover

Tensor a system with the regular representation of a finite quotient F.
Evaluation of the inertia invariants at one representative per orbit is
injective. It is surjective precisely when inertia in the cover acts
trivially. This makes triviality a maximal dimension condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {G F V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]

/-- The diagonal action on functions on a finite quotient, with the
right regular action on their argument. -/
def regularTwist (f : G →* F) (ρ : Representation ℂ G V) :
    Representation ℂ G (F → V) where
  toFun g := LinearMap.pi fun a => (ρ g).comp (LinearMap.proj (a * f g))
  map_one' := by
    ext u a
    change ρ 1 (u (a * f 1)) = u a
    rw [map_one ρ,map_one,mul_one,End.one_apply]
  map_mul' g h := by
    ext u a
    change ρ (g*h) (u (a * f (g*h))) = ρ g (ρ h (u (a * f g * f h)))
    rw [map_mul ρ,map_mul,End.mul_apply,mul_assoc]

namespace regularTwist

variable (f : G →* F) (ρ : Representation ℂ G V) (I : Subgroup G)

abbrev fixed := (pull (regularTwist f ρ) I.subtype).invariants

def evaluate : fixed f ρ I →ₗ[ℂ] ((F ⧸ I.map f) → V) where
  toFun u a := u.val a.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem representative (x : F) :
    ∃ g ∈ I, f g = (x : F ⧸ I.map f).out⁻¹ * x :=
  Subgroup.mem_map.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : F ⧸ I.map f)))

theorem invariant (u : fixed f ρ I) (x : F) {g : G} (h : g ∈ I) :
    ρ g (u.val (x * f g)) = u.val x :=
  congrFun (((pull (regularTwist f ρ) I.subtype).mem_invariants _).mp u.property ⟨g,h⟩) x

theorem injective : Function.Injective (evaluate f ρ I) := by
  intro u v e
  ext x
  obtain ⟨g,h,k⟩ := representative f I x
  let t := (x : F ⧸ I.map f).out
  have u' := invariant f ρ I u t h
  have v' := invariant f ρ I v t h
  have p : t * f g = x := by rw [k]; exact mul_inv_cancel_left _ _
  rw [p] at u' v'
  have k : ρ g (u.val x) = ρ g (v.val x) :=
    u'.trans ((congrFun e (x : F ⧸ I.map f)).trans v'.symm)
  have := congrArg (ρ g⁻¹) k
  rwa [← End.mul_apply,← End.mul_apply,← map_mul,inv_mul_cancel,map_one ρ,
    End.one_apply,End.one_apply] at this

theorem evaluation_onto :
    Function.Surjective (evaluate f ρ I) ↔ ∀ g ∈ I, f g = 1 → ρ g = 1 := by
  constructor
  · intro s g h k
    ext v
    obtain ⟨u,e⟩ := s (fun _ => v)
    let a : F ⧸ I.map f := (1 : F)
    have p : u.val a.out = v := congrFun e a
    have l := invariant f ρ I u a.out h
    rwa [k,mul_one,p] at l
  intro h v
  choose g a b using representative f I
  let q := fun x : F => (x : F ⧸ I.map f)
  let u := fun x : F => ρ (g x)⁻¹ (v (q x))
  have p (x : F) : f (g x) = (q x).out⁻¹ * x := b x
  have mem : u ∈ fixed f ρ I := by
    rw [fixed,Representation.mem_invariants]
    intro y
    funext x
    change ρ y.val (u (x * f y.val)) = u x
    have t : q (x * f y.val) = q x := by
      symm
      apply QuotientGroup.eq.mpr
      rw [inv_mul_cancel_left]
      exact ⟨_,y.property,rfl⟩
    have l := h _ (I.mul_mem (I.mul_mem (a x) y.property)
      (I.inv_mem (a (x * f y.val)))) (by
        rw [map_mul,map_mul,map_inv,p,p,t]
        group)
    have r : ρ (y.val * (g (x * f y.val))⁻¹) = ρ (g x)⁻¹ := by
      rw [← mul_one (ρ (g x)⁻¹),← l,← map_mul]
      congr 1
      group
    dsimp only [u]
    rw [t,← End.mul_apply,← map_mul,r]
  refine ⟨⟨u,mem⟩,?_⟩
  funext t
  have ex : q t.out = t := QuotientGroup.out_eq' t
  have k := h _ (I.inv_mem (a t.out)) (by rw [map_inv,p,ex,inv_mul_cancel,inv_one])
  change ρ (g t.out)⁻¹ (v (q t.out)) = v t
  rw [k,ex,End.one_apply]

variable [Finite F] [FiniteDimensional ℂ V]

theorem rank_le :
    finrank ℂ (fixed f ρ I) ≤ finrank ℂ ((F ⧸ I.map f) → V) :=
  LinearMap.finrank_le_finrank_of_injective (injective f ρ I)

theorem rank_eq :
    finrank ℂ (fixed f ρ I) = finrank ℂ ((F ⧸ I.map f) → V) ↔
      ∀ g ∈ I, f g = 1 → ρ g = 1 := by
  constructor
  · intro e
    exact (evaluation_onto f ρ I).mp
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp (injective f ρ I))
  intro h
  exact (LinearEquiv.ofBijective _ ⟨injective f ρ I,(evaluation_onto f ρ I).mpr h⟩).finrank_eq

end regularTwist

end CatLib.Frobenius.External.Companion
