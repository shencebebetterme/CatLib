/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:30:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CornerCompatibility
public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks

/-! # Testing the primitive equations on simple summands

Project both endpoints of each edge into the summand carrying the
cocycle. Naturality preserves the prescribed differences. The same
four-point section on the ambient fiber works for every summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open Sphere Boundary groupCohomology Constituent Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

private def projectCocycle (L : End ℂ V) (e : ∀ g v, L (ρ g v) = ρ g (L v))
    (b : cocycles₁ (Rep.of ρ)) : cocycles₁ (Rep.of ρ) :=
  ⟨fun g => L (b g),(mem_cocycles₁_iff _).mpr fun g h => by
    rw [(mem_cocycles₁_iff b).mp b.2,map_add,e]⟩

theorem cocycle_by_atoms [FiniteDimensional ℂ V] (semi : ρ.IsSemisimpleRepresentation)
    (A : cocycles₁ (Rep.of ρ) → Prop) (zero : A 0)
    (add : ∀ b c, A b → A c → A (b+c))
    (simple : ∀ U : Subrepresentation ρ, IsAtom U → ∀ b : cocycles₁ (Rep.of ρ),
      (∀ g, b g ∈ U) → A b) (b : cocycles₁ (Rep.of ρ)) : A b := by
  suffices ∀ U : Subrepresentation ρ, ∀ c : cocycles₁ (Rep.of ρ), (∀ g, c g ∈ U) →
      A c from this ⊤ b (fun _ => Submodule.mem_top)
  intro U
  induction d : finrank ℂ U.toSubmodule using Nat.strong_induction_on generalizing U with
  | h d ih =>
    intro b mem
    by_cases bot : U = ⊥
    · have eq : b = 0 := by
        apply Subtype.ext
        funext g
        have e := mem g
        rw [bot] at e
        exact e
      rwa [eq]
    by_cases atom : IsAtom U
    · exact simple U atom b mem
    obtain ⟨W,lt,nz⟩ : ∃ W < U, W ≠ ⊥ := by
      by_contra! no
      exact atom ⟨bot,no⟩
    obtain ⟨q,i,hq⟩ := split semi W
    let K : Subrepresentation ρ := {
      toSubmodule := LinearMap.ker q
      apply_mem_toSubmodule := fun g {v} hv => by
        change q (ρ g v) = 0
        rw [hq,show q v = 0 from hv,map_zero] }
    have lt' : U ⊓ K < U := by
      apply lt_of_le_of_ne inf_le_left
      intro eq
      apply nz
      apply bot_unique
      intro v hv
      have a : q v = 0 := (inf_eq_left.mp eq) (lt.le hv)
      exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val ((i ⟨v,hv⟩).symm.trans a))
    let P := W.toSubmodule.subtype.comp q
    have e (g v) : P (ρ g v) = ρ g (P v) := congrArg Subtype.val (hq g v)
    let Q := LinearMap.id - P
    have f (g v) : Q (ρ g v) = ρ g (Q v) := by
      change ρ g v - P (ρ g v) = ρ g (v - P v)
      rw [e,map_sub]
    have descend (T : Subrepresentation ρ) (l : T < U) :=
      ih _ ((Submodule.finrank_lt_finrank_of_lt
        (show T.toSubmodule < U.toSubmodule from l)).trans_eq d) T rfl
    have hu := descend W lt (projectCocycle ρ P e b) (fun g => (q (b g)).property)
    have hv := descend (U ⊓ K) lt' (projectCocycle ρ Q f b) (by
      intro g
      refine ⟨U.toSubmodule.sub_mem (mem g) (lt.le (q (b g)).property),?_⟩
      change q (b g - (q (b g) : V)) = 0
      rw [map_sub,i,sub_self])
    have eq : projectCocycle ρ P e b + projectCocycle ρ Q f b = b := by
      apply Subtype.ext
      funext g
      exact add_sub_cancel (P (b g)) (b g)
    rw [← eq]
    exact add _ _ hu hv

end

variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : FourForms V r) (ρ : Representation ℂ (Ordered r n) V) (p : Packets n)
    (ss : EdgeSemisimple ρ p)

local notation "B" => Rep.of ρ

private theorem combine {b c : cocycles₁ (Rep.of ρ)} {u v : Flag → V}
    (hu : Primitives S ρ p ss b u) (hv : Primitives S ρ p ss c v) :
    Primitives S ρ p ss (b+c) (u+v) := by
  intro s x y e
  obtain ⟨a,d,f⟩ := hu e
  obtain ⟨a',d',f'⟩ := hv e
  have add : restrict (b+c) (p.edge r e) = restrict b (p.edge r e) + restrict c (p.edge r e) := rfl
  simp only [Pi.add_apply,add,map_add,add_sub_add_comm,a,d,f,a',d',f']
  exact ⟨rfl,rfl,trivial⟩

def SimpleTests : Prop :=
  ∀ U : Subrepresentation ρ, IsAtom U → FixedCorner U.toRepresentation p →
    ∀ b : cocycles₁ (Rep.of ρ), (∀ g, b g ∈ U) →
      (¬ ∃ v : V, ∀ x, diagonal x → ρ (p.loopAt r x) v - v = b (p.loopAt r x)) →
      ∃ u, Primitives S ρ p ss b u

theorem compatible_iff_simple [FiniteDimensional ℂ V] (hr : 0 < r)
    (semi : ρ.IsSemisimpleRepresentation) :
    Compatible S ρ p ↔ ∃ h : EdgeSemisimple ρ p, SimpleTests S ρ p h := by
  rw [compatible_iff]
  refine ⟨fun ⟨h,solve⟩ => ⟨h,fun _ _ _ b _ _ => solve b⟩,?_⟩
  rintro ⟨h,test⟩
  refine ⟨h,?_⟩
  refine cocycle_by_atoms ρ semi (fun b => ∃ u, Primitives S ρ p h b u) ?_ ?_ ?_
  · exact primitives_of_common S ρ p h 0 0 (fun x _ => by rw [map_zero,sub_zero]; rfl)
  · rintro b c ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,combine S ρ p h hu hv⟩
  intro U atom b mem
  by_cases c : ∃ v : V, ∀ x, diagonal x → ρ (p.loopAt r x) v - v = b (p.loopAt r x)
  · obtain ⟨v,hv⟩ := c
    exact primitives_of_common S ρ p h b v hv
  by_cases fixed : FixedCorner U.toRepresentation p
  · exact test U atom fixed b mem c
  obtain ⟨L,i,e⟩ := split semi U
  refine primitives_of_projection S ρ p hr h b (U.toSubmodule.subtype.comp L)
    (fun g v => congrArg Subtype.val (e g v)) (fun g => congrArg Subtype.val (i ⟨_,mem g⟩)) ?_
  intro s x hs hx distinct nc v a t
  have eq : L v = 0 := by
    by_contra ne
    exact fixed ⟨s,x,hs,hx,distinct,nc,L v,ne,(e _ _).symm.trans (congrArg L a),
      (e _ _).symm.trans (congrArg L t)⟩
  exact congrArg Subtype.val eq

end CatLib.Frobenius.Hodge

namespace CatLib.Frobenius.External
open Hodge Sphere

def SimpleChambers (r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    ∃ S : FourForms V r, ∀ {m : ℕ}, 5 ≤ m → ∀ (ρ : Representation ℂ (Ordered r m) V),
      ρ.IsSemisimpleRepresentation → ∀ p : Packets m,
        ∃ h : EdgeSemisimple ρ p, SimpleTests S ρ p h

theorem orderedFormsAt_iff_simple {r : ℕ} (hr : 0 < r) :
    OrderedFormsAt r ↔ SimpleChambers r := by
  constructor
  · intro forms V _ _ _
    obtain ⟨S,h⟩ := forms V
    exact ⟨S,fun hm ρ ss p => (compatible_iff_simple S ρ p hr ss).mp (h hm ρ ss p)⟩
  intro test V _ _ _
  obtain ⟨S,h⟩ := test V
  exact ⟨S,fun hm ρ ss p => (compatible_iff_simple S ρ p hr ss).mpr (h hm ρ ss p)⟩

end CatLib.Frobenius.External
