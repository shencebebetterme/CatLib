/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:11:16 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitRanks

/-! # Projection of the solution space of a varying system

Allow auxiliaries for local primitives and another block of unknowns
for the global primitive. Equality of two dimensions detects whether
every solution of the first system admits an extension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
variable {X Y Z I : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]


def augmented (L : I → X →ₗ[ℂ] Y) (p : X →ₗ[ℂ] Z) :
    (I × Dual ℂ Y) ⊕ Dual ℂ Z → Dual ℂ X :=
  Sum.elim (fun i => i.2.comp (L i.1)) (fun z => z.comp p)

theorem solutions_augmented (L : I → X →ₗ[ℂ] Y) (p : X →ₗ[ℂ] Z) :
    solutions (augmented L p) = solutions L ⊓ p.ker := by
  ext x
  rw [Submodule.mem_inf,LinearMap.mem_ker,solutions_iff,solutions_iff]
  constructor
  · intro h
    exact ⟨fun i => (forall_dual_apply_eq_zero_iff ℂ _).mp fun l => h (.inl (i,l)),
      (forall_dual_apply_eq_zero_iff ℂ _).mp fun l => h (.inr l)⟩
  · rintro ⟨hx,hz⟩ (⟨i,l⟩|l)
    · change l (L i x) = 0
      rw [hx,map_zero]
    · change l (p x) = 0
      rw [hz,map_zero]

theorem image_dimension [FiniteDimensional ℂ X] (S : Submodule ℂ X) (p : X →ₗ[ℂ] Z) :
    finrank ℂ (S.map p) + finrank ℂ ↥(S ⊓ p.ker) = finrank ℂ S := by
  have n := (p.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (S.equivSubtypeMap _).finrank_eq,Submodule.map_comap_subtype] at n
  exact n

theorem image_open [FiniteDimensional ℂ X] {L : Point κ → I → X →ₗ[ℂ] Y}
    (h : ∀ i x, Varies (fun φ => L φ i x))
    (p : X →ₗ[ℂ] Z) :
    ∃ d : ℕ, Generic (fun φ => finrank ℂ ((solutions (L φ)).map p) = d) := by
  have k (j) (x : X) : Varies (fun φ => augmented (L φ) p j x) := by
    rcases j with ⟨i,l⟩|l
    · exact (h i x).map l
    · exact Varies.const (l (p x))
  obtain ⟨d,a⟩ := nullity_open (L := L) h
  obtain ⟨e,b⟩ := nullity_open (L := fun φ => augmented (L φ) p) k
  refine ⟨d-e,(a.and b).mono fun φ t => ?_⟩
  rw [← t.1,← t.2,solutions_augmented,← image_dimension (solutions _) p,Nat.add_sub_cancel]

variable {J : Type}

def extendBy (L : I → X →ₗ[ℂ] Y) (p : J → X →ₗ[ℂ] Y) (B : J → Z →ₗ[ℂ] Y) :
    I ⊕ J → X × Z →ₗ[ℂ] Y :=
  Sum.elim (fun i => (L i).comp (LinearMap.fst _ _ _))
    (fun j => (p j).comp (LinearMap.fst _ _ _) - (B j).comp (LinearMap.snd _ _ _))

theorem extend_iff {L : I → X →ₗ[ℂ] Y} {p : J → X →ₗ[ℂ] Y} {B : J → Z →ₗ[ℂ] Y}
    {x : X} {z : Z} :
    (x,z) ∈ solutions (extendBy L p B) ↔ x ∈ solutions L ∧ ∀ j, p j x = B j z := by
  rw [solutions_iff,solutions_iff]
  constructor
  · intro t
    exact ⟨fun i => t (.inl i), fun j => sub_eq_zero.mp (t (.inr j))⟩
  · rintro ⟨h,e⟩ (i|j)
    · exact h i
    · exact sub_eq_zero.mpr (e j)

def Extends (L : I → X →ₗ[ℂ] Y) (p : J → X →ₗ[ℂ] Y) (B : J → Z →ₗ[ℂ] Y) :=
  ∀ x, (∀ i, L i x = 0) → ∃ z, ∀ j, p j x = B j z

theorem extends_iff [FiniteDimensional ℂ X] (L : I → X →ₗ[ℂ] Y)
    (p : J → X →ₗ[ℂ] Y) (B : J → Z →ₗ[ℂ] Y) :
    Extends L p B ↔
      finrank ℂ ((solutions (extendBy L p B)).map (LinearMap.fst ℂ X Z)) =
        finrank ℂ (solutions L) := by
  let R := (solutions (extendBy L p B)).map (LinearMap.fst ℂ X Z)
  have le : R ≤ solutions L := by
    rintro _ ⟨⟨x,z⟩,e,rfl⟩
    exact (extend_iff.mp e).1
  constructor
  · intro t
    have eq : R = solutions L := le_antisymm le fun x h => by
      obtain ⟨z,w⟩ := t x (solutions_iff.mp h)
      exact ⟨(x,z),extend_iff.mpr ⟨h,w⟩,rfl⟩
    exact congrArg (fun S : Submodule ℂ X => finrank ℂ S) eq
  · intro d x h
    have m : x ∈ R := (Submodule.eq_of_le_of_finrank_eq le d).symm ▸ solutions_iff.mpr h
    obtain ⟨⟨_,z⟩,w,rfl⟩ := m
    exact ⟨z,(extend_iff.mp w).2⟩

theorem transfer [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
    (L : Point κ → I → X →ₗ[ℂ] Y) (p : Point κ → J → X →ₗ[ℂ] Y)
    (B : Point κ → J → Z →ₗ[ℂ] Y)
    (h : ∀ i x, Varies (fun φ => L φ i x)) (k : ∀ j x, Varies (fun φ => p φ j x))
    (t : ∀ j z, Varies (fun φ => B φ j z)) :
    ∃ m χ, Extends (L (atTime κ m)) (p (atTime κ m)) (B (atTime κ m)) ↔
      Extends (L (atRoots κ χ)) (p (atRoots κ χ)) (B (atRoots κ χ)) := by
  let E (φ : Point κ) := extendBy (L φ) (p φ) (B φ)
  have a (i) (x : X × Z) : Varies (fun φ => E φ i x) := by
    rcases i with i | j
    · exact h i x.1
    · exact (k j x.1).sub (t j x.2)
  obtain ⟨_,u⟩ := nullity_open (L := L) h
  obtain ⟨_,v⟩ := image_open (L := E) a (LinearMap.fst ℂ X Z)
  obtain ⟨m,χ,⟨c,d⟩,e,f⟩ := (u.and v).pair
  refine ⟨m,χ,?_⟩
  dsimp only [E] at d f
  rw [extends_iff,extends_iff,c,d,e,f]
end CatLib.Frobenius.Growth.Torus
