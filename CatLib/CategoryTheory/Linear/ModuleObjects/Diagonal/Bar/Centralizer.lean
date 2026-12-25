/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:01:48 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Evaluation


/-! # The subalgebra of cochains intertwining a restricted action
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
variable {G : Type*} [Ring G] [Bialgebra k G] (f : G →ₐc[k] H)

/-- The centralizer in the bar algebra of the iterated coproduct of the image. -/
def centralizer (n : ℕ) : Subalgebra k (power k H n) :=
  Subalgebra.centralizer k (Set.range (fun a => diagonal k H n (f a)))

variable {n : ℕ}

theorem mem_centralizer {x : power k H n} :
    x ∈ centralizer f n ↔ ∀ a, Commute (diagonal k H n (f a)) x := by
  rw [centralizer, Subalgebra.mem_centralizer_iff]
  exact ⟨fun h a => h _ ⟨a,rfl⟩, fun h _ ⟨a,ha⟩ => ha ▸ (h a).eq⟩

/-- Intertwining on arbitrary modules is equivalent to commuting
in the bar algebra. -/
theorem in_range_iff (x : power k H n) :
    equiv k H n x ∈ (inclusion 𝒱 f _).range ↔ x ∈ centralizer f n := by
  rw [in_range, mem_centralizer]
  constructor
  · intro h a
    apply (equiv k H n).injective
    rw [map_mul, map_mul]
    apply cochain_ext
    intro X
    change (equiv k H n x).asHom.app X ≫
      (representation k H 𝒱 n (diagonal k H n (f a))).asHom.app X =
      (representation k H 𝒱 n (diagonal k H n (f a))).asHom.app X ≫ (equiv k H n x).asHom.app X
    rw [representation_diagonal]
    exact (h X a).symm
  · intro h X a
    have e := congrArg (equiv k H n) (h a).eq
    rw [map_mul, map_mul] at e
    have t := NatTrans.congr_app (congrArg End.asHom e.symm) X
    change (representation k H 𝒱 n (diagonal k H n (f a))).asHom.app X ≫
      (equiv k H n x).asHom.app X = (equiv k H n x).asHom.app X ≫
      (representation k H 𝒱 n (diagonal k H n (f a))).asHom.app X at t
    rwa [representation_diagonal] at t

variable (n)

/-- The version of Proposition 7 for an arbitrary homomorphism of bialgebras. -/
def restrictEquiv :
    Cochains (pull 𝒱 f) (Fin (n+1)) ≃ₐ[k] centralizer f n :=
  let v := (equiv k H n).symm.toAlgHom.comp (inclusion 𝒱 f (Fin (n+1)))
  let w := v.codRestrict (centralizer f n) (by
    intro x
    rw [← in_range_iff]
    exact ⟨x, ((equiv k H n).apply_symm_apply _).symm⟩)
  AlgEquiv.ofBijective w (by
    constructor
    · intro x y h
      exact inclusion_injective f ((equiv k H n).symm.injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨y,hy⟩ := (in_range_iff f x.val).mpr x.property
      exact ⟨y, Subtype.ext ((equiv k H n).symm_apply_eq.mpr hy)⟩)

theorem restrictEquiv_val (x : Cochains (pull 𝒱 f) (Fin (n+1))) :
    (restrictEquiv f n x).val = read (inclusion 𝒱 f _ x) := rfl

theorem restrictEquiv_forget (x : Cochains (pull 𝒱 f) (Fin (n+1))) :
    equiv k H n (restrictEquiv f n x).val = inclusion 𝒱 f _ x :=
  (equiv k H n).apply_symm_apply _

/-- The identity functor gives exactly the invariant bar algebra. -/
abbrev identityEquiv (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] (n : ℕ) :
    Cochains (𝟭 (Modules k H)) (Fin (n+1)) ≃ₐ[k] centralizer (BialgHom.id k H) n :=
  restrictEquiv (BialgHom.id k H) n

end CatLib.ModuleObjects.Diagonal.Bar
