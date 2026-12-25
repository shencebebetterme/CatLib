/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:34:37 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # The scalar action in the presence of noncommuting group elements -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open scoped CatLib.FiniteGroupRepresentations CatLib.FiniteVectorSpaces
-- The counterexample includes characteristic two.
example : ¬ DavydovYetter.Bar.scalarOrder (ZMod 2) (DavydovYetter.Bar.GroupExample.centralizer (ZMod 2) (Equiv.Perm (Fin 3))) :=
  DavydovYetter.Bar.GroupExample.symmetric_three (ZMod 2)

#print axioms DavydovYetter.Bar.scalarAction_apply
#print axioms DavydovYetter.Bar.carry_apply
#print axioms DavydovYetter.Bar.carry_eq_iff
#print axioms DavydovYetter.Bar.scalarAction_of_full
#print axioms DavydovYetter.Bar.scalarAction_identity_iff
#print axioms DavydovYetter.Bar.GroupExample.symmetric_three
