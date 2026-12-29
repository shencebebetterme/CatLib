/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Domains

@[expose] public section
namespace Papers.Rank4
export CatLib.RankFour.Census (Domains ordinaryDomains signedEntries mem_signedEntries signedDomains)
end Papers.Rank4

namespace Papers.Rank4.Domains
export CatLib.RankFour.Census.Domains (Admits)
end Papers.Rank4.Domains
