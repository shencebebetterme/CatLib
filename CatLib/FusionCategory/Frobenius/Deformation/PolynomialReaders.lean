/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:45:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PolynomialWeights
public import CatLib.FusionCategory.Frobenius.TorsionDetection

/-! # Polynomial dependence of cocycle tests on generator matrices
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 695000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
open Axes Growth.Torus groupCohomology
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Axes V]
    {R : Ω → Representation ℂ G V} {S : Set G}

def Action (x : Ω → I → ℂ) (R : Ω → Representation ℂ G V) :=
  ∀ g, Family x (fun z => R z g)

theorem Action.group {H : Type} [Group H] (h : Action x R) (f : H →* G) :
    Action x (fun z => (R z).comp f) := fun g => h (f g)

theorem Action.generated {E : Type} {b : E → G} (gen : Submonoid.closure (range b) = ⊤)
    (h : ∀ i, Family x (fun z => R z (b i))) : Action x R := by
  intro g
  have a : g ∈ Submonoid.closure (range b) := by rw [gen]; trivial
  induction a using Submonoid.closure_induction with
  | mem g m => obtain ⟨i,rfl⟩ := m; exact h i
  | one =>
    simp only [map_one]
    exact Family.hom fun _ k => k
  | mul g j _ _ a b =>
    simp only [map_mul]
    exact Family.hom fun _ k => a.app (b.app k)

variable [Finite S]

structure Evaluator (x : Ω → I → ℂ) (R : Ω → Representation ℂ G V)
    (S : Set G) [Finite S] where
  read : Ω → G → (S → V) →ₗ[ℂ] V
  family : ∀ g, Family x (fun z => read z g)
  eval : ∀ z g (b : cocycles₁ (Rep.of (R z))), read z g (restrict (V := V) b S) = b g

theorem evaluator (a : Action x R) (gen : Submonoid.closure S = ⊤) :
    Nonempty (Evaluator x R S) := by
  have t (g) : ∃ f : Ω → (S → V) →ₗ[ℂ] V, Family x f ∧
      ∀ z (b : cocycles₁ (Rep.of (R z))), f z (restrict (V := V) b S) = b g := by
    have m : g ∈ Submonoid.closure S := by rw [gen]; trivial
    induction m using Submonoid.closure_induction with
    | mem g hg =>
      exact ⟨fun _ => LinearMap.proj (⟨g,hg⟩ : S),Family.hom fun _ hu => hu.get ⟨g,hg⟩,fun _ _ => rfl⟩
    | one => exact ⟨fun _ => 0,Family.zero,fun _ b => (cocycles₁_map_one b).symm⟩
    | mul g j _ _ p q =>
      obtain ⟨f,h,u⟩ := p
      obtain ⟨k,m,v⟩ := q
      refine ⟨fun z => (R z g).comp (k z) + f z,
        Family.hom fun _ l => ((a g).app (m.app l)).add (h.app l),fun z b => ?_⟩
      rw [LinearMap.add_apply,LinearMap.comp_apply,u,v]
      exact ((mem_cocycles₁_iff _).mp b.2 g j).symm
  choose f h v using t
  exact ⟨fun z g => f g z,h,fun z g => v g z⟩

/-- Regard a single fibre as a constant family to invoke the abstract
linear tests for a reader. -/
def Evaluator.fibre (e : Evaluator x R S) (z : Ω) {ℓ : ℕ} [Fact ℓ.Prime]
    (κ : ℂ ≃+* PadicAlgCl ℓ) : Reader (fun _ : Point κ => R z) S where
  read _ := e.read z
  varies _ _ := Varies.const _
  eval _ := e.eval z

end CatLib.Frobenius.Deformation
