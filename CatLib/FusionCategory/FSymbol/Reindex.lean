/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:41:34 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Numbering
public import CatLib.FusionCategory.FSymbol.Restrict

/-! # Reindexing complete trivalent bases -/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k S T : Type*} [Field k] [Fintype S] [Fintype T]
    {N : S → S → S → Prop} {M : T → T → T → Prop}
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]
    (P : Realization k C N) (Q : Realization k D M)

section
variable (f : S ≃ T) (h : ∀ a b c, N a b c ↔ M (f a) (f b) (f c))

/-- Restriction along a bijection of all labels. -/
def reindex : Realization k D N :=
  Q.restrict f f.injective h (fun _ _ x _ => f.surjective x)

theorem reindex_generates (q : Q.Generates) : (Q.reindex f h).Generates := by
  intro Y
  obtain ⟨n,l,w⟩ := q Y
  obtain ⟨l',rfl⟩ : ∃ l' : Fin n → S, f ∘ l' = l :=
    ⟨f.symm ∘ l,funext fun _ => f.apply_symm_apply _⟩
  exact ⟨n,l',w⟩

theorem reindex_unital {e : S} {e' : T} {ε : 𝟙_ D ≅ Q.X e'}
    (u : Q.IsUnital e' ε) (hf : f e = e') :
    ∃ δ, (Q.reindex f h).IsUnital e δ := by
  subst e'
  exact ⟨ε,u.restrict Q f f.injective h (fun _ _ x _ => f.surjective x)⟩

end

/-- A tensor equivalence induces a bijection of labels. The chosen
isomorphisms witness the map of objects, and all multiplicities agree. -/
theorem label_change (p : P.Generates) (q : Q.Generates)
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal] :
    ∃ f : S ≃ T, (∀ a, Nonempty (E.functor.obj (P.X a) ≅ Q.X (f a))) ∧
      ∀ a b c, fusionMultiplicity k (Q.X (f a)) (Q.X (f b)) (Q.X (f c)) =
        fusionMultiplicity k (P.X a) (P.X b) (P.X c) := by
  let i := P.classes p
  let j := Q.classes q
  let f := (i.trans (SimpleClass.equivOfEquivalence E)).trans j.symm
  have eq (a : S) : j (f a) = SimpleClass.equivOfEquivalence E (i a) := j.apply_symm_apply _
  let t (a : S) : E.functor.obj (P.X a) ≅ Q.X (f a) :=
    (E.functor.mapIso (P.repIso p a)).symm ≪≫ (SimpleClass.mapRepIso E.functor (i a)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (eq a).symm) ≪≫ Q.repIso q (f a)
  refine ⟨f,fun a => ⟨t a⟩,fun a b c => ?_⟩
  exact (fusionMultiplicity_congr k (t a).symm (t b).symm (t c).symm).trans
    (fusionMultiplicity_map k E.functor _ _ _)

end FSymbol.Realization
