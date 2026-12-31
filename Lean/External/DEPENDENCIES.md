# Source map for the diameter bound

The alternating input is `Improved.Main` at the revision cited in the manuscript. The only external mathematical premise is `TauCeti.ClassificationStatement.{0}`, in the convention of [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/Statement.lean#L4923-L4925). The classification proof is outside the imports. The CFSG package provides auxiliary definitions and lemmas. It includes the 38 matrix data files read by NativeSporadic. The source excerpts below keep the indicated declarations. Their proofs are unchanged except for the documented F4 substitution. The finite checks below are proved in their consuming modules. All remaining sources are unchanged. Only the selected source closure, license notices, local Lake configuration and required widget assets are kept. There are no precompiled theorem inputs or inspection-only interfaces.

| Package | Revision and original directory | Modules | Use |
| --- | --- | ---: | --- |
| diameter | [seaneberhard/alternating-diameter-lean](https://github.com/seaneberhard/alternating-diameter-lean/tree/cbf53a612b7e1b69a4e7524b0772108b6903a3a3/diameter) | 333 | Thomas–Eberhard alternating diameter bound and word balls |
| powergap | [seaneberhard/finitary-gromov-lean](https://github.com/seaneberhard/finitary-gromov-lean/tree/859b0cb530eb8241285ecf86e438d71b28d38e0a/powergap) | 2180 | The small-order bounds `endpoint_diameter` and `simple_diameter` |
| growthgap | [agupta/math](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/gromov-growth-gap/lean) | 247 | Growth gap results used by PowerGap |
| TauCeti | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | 1181 | Classification statement, indexed carriers and universe transport |
| cfsg | [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG/tree/b78a4e29973b8eaa19bd9f951f597338d80ff356) | 1854 | Classical and exceptional matrix models, transports, group orders and outer automorphism formulas. The finite checks are proved locally by the Lean kernel. |
| MarotiOrdersOfPrimitiveGroups | [mahdi-jfri/MarotiOrdersOfPrimitiveGroups](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/tree/024b9e6b063e6f74f60025cf52f70a0578f1eca0) | 18 | Root subgroups and pairings in the classical groups, orders and automorphisms in the exceptional groups |
| batteries, Qq, aesop | 187, 14, 132 modules | 333 | Data structures, quotations and tactics |
| proofwidgets, importGraph, LeanSearchClient, plausible | 16, 38, 4, 13 modules | 71 | Widgets, import analysis, search and testing support |
| Cli | Lake dependency of importGraph | 3 | Required by importGraph and imported explicitly in the global audit |

The first line of each local lakefile records the repository and commit. The package configurations select the included libraries and replace transitive Git paths with local paths. ProofWidgets uses nine tracked JavaScript assets directly. PowerGap uses a 256 MiB thread stack, a recursion depth of 32768 and a default heartbeat limit of 1500000 for large proof terms. The diameter subproject supplies the Anthropic MIT notice for extracted material. No blanket license for the rest of that subproject was found in the pinned tree.

Lean 4.36.0 and [Mathlib 4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) are pinned. The isolated cache contains only the 8713 Mathlib modules reached by these imports. The compiler's standard library is part of the toolchain.

Run `Verification/guard --audit` in the Lean root to check the source inventory, the saved build record if present and the corresponding build products if available. Run `Verification/guard` for a fresh guarded build with empty output and no existing Build.log. The guard invokes Lean directly and does not download packages or rebuild Mathlib. For incremental development, `--preflight SHA` and `--incremental SHA` require an explicit inventory digest and verify each product against its source, options and dependencies. This mode cannot serve as clean-build evidence. The global audit checks imported theorems and logical definitions, including private and generated declarations. It compares the imported modules with the source names and traces every local proof module from the public statements. The classification premise, group and generator quantifiers, scale, attained maximum and word witnesses are expanded in the audit. If several modules generate the same theorem, each occurrence is checked for matching type and universe parameters, and each proof body is checked for its own dependencies. Compiler-only executable code is counted separately. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Finite checks in the AxiomMath model lemmas

The proof imports neither the classification theorem nor a module from the top-level `Certificates` library. The source of the helper lemmas is [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG/tree/b78a4e29973b8eaa19bd9f951f597338d80ff356). The following changes keep the theorem statements and public models intact.

- Removed the 1868 lines importing that library from 187 modules. The M11, E8 commutator and large Ree checks import their data modules directly. The aggregate certificate theorems are absent.
- In 51 of these modules, 519 projections from bundled computations are replaced by local proofs. Of these, 513 use `decide +kernel` at the original goal. The six root-string checks in [ChevalleyStrings](cfsg/CFSG/Blueprint/ChevalleyStrings.lean) use the two soundness lemmas for coordinates and pairs. Each of the four premises is decided by the kernel. The bounds on the six finite loops are 19, 93, 41, 198, 355 and 961, in the order G2, F4, D4, E6, E7 and E8.
- The Boolean definitions used by these soundness lemmas are included in [ChevStrSound](cfsg/CFSG/Certificates/Kernel/ChevStrSound.lean) alongside their proofs. They come from [ChevStrK](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/Certificates/Data/Kernel/ChevStrK.lean#L9-L80), original SHA-256 `61801264bee8993cd8e2c0c42806ea73276463ddb5ca9d7910f23c208f4895f5`. The historical name of the internal CFSG directory is preserved.

## Upstream source excerpts

The following files retain only the indicated declarations and the imports and namespaces they require. This keeps unrelated central extension and odd-order proof chains out of the build. The links use the pinned revisions. The F4 files keep the diagram and normal form arguments without unrelated local analyses.

- [CFSG.LieType.Steinberg.CentralExt.OrthogonalPerfect](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/LieType/Steinberg/CentralExt/OrthogonalPerfect.lean#L16-L54) keeps lines 16–54. Original file SHA-256 is `0c3b2b0e5205a1c9a8ae8cf939e307c3a3c2e583d52581ea413d03c2ceb9e0e7`.
- [CFSG.LocalAnalysis.SectionRank.EvenCover.Orthogonal](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/LocalAnalysis/SectionRank/EvenCover/Orthogonal.lean#L126-L152) keeps lines 126–129, 135–152. Original file SHA-256 is `bb2ec1cf24cb9e70288d2ed5d62197ac13ac0e1d50e19cbfd1b6a3021df7d0f0`.
- [CFSG.HardMathSupport.Timmesfeld.Tables.T1b.OrthOdd](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/HardMathSupport/Timmesfeld/Tables/T1b/OrthOdd.lean#L104-L113) keeps lines 104–113. Original file SHA-256 is `635b2afbe71ee78c5a9722592f13d0fc2a32d69c2b7ede94a7ffa989fdd8a27a`.
- [CFSG.LieType.Chevalley.EvenF4SimplePairs](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/LieType/Chevalley/EvenF4SimplePairs.lean#L14-L309) keeps lines 14–309. Original file SHA-256 is `cc987cb743de9759c81607e73c932d20d58e6e8b4c7dd946ddf5770669647dab`.
- [CFSG.LieType.Chevalley.EvenF4AutomorphismNormalForm](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/LieType/Chevalley/EvenF4AutomorphismNormalForm.lean#L17-L242) keeps lines 17–173, 205–242. Original file SHA-256 is `4336e784acc75aa8cc9c77d77ba722846d3fe215b8237f12c9bba672fc02ea54`.

In `ree_exists_conj_mul_pow`, both branches use the general theorems `exceptional_ordinary_Sylow_opposition` and `exists_perm_map_simple`. They apply to F4 as well. This replaces two specialized invocations in the original proof. The general theorems use the kernel-checked root certificates.

The following three excerpts supply the torus coordinates and compatibility equations used in the twisted E6 outer automorphism count.

- [CFSG.RankThree.PartOne.TCX.Tri.TorusCentral](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/RankThree/PartOne/TCX/Tri/TorusCentral.lean#L19-L41) keeps lines 19–41. Original file SHA-256 is `ff1cedcd5a2bf2d75516ea3c5c7dcb7f16c917298cf917c8256b23c0835f54a4`.
- [CFSG.HardMathSupport.Lang.Coordinator.OuterFixedOrderTwistedE6Diag](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/HardMathSupport/Lang/Coordinator/OuterFixedOrderTwistedE6Diag.lean#L18-L25) keeps lines 18–25. Original file SHA-256 is `8fa9f72b0af2856301db26ff372e90ca5964809ec5180864a40760f0c490ad35`.
- [CFSG.HardMathSupport.Dickson.Sec6.I923Fam.TwE6Aux.Diag](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/HardMathSupport/Dickson/Sec6/I923Fam/TwE6Aux/Diag.lean#L124-L236) keeps lines 124–134, 163–236. Original file SHA-256 is `35e10cb1d9eaadf27887cd51eba2a73d117577043abe4fc8db12f6ab01d8468f`.

The following excerpt supplies exceptional order formulas and bounds on outer automorphisms. The local proof treats F4 and twisted E6 separately.

- [Maroti.Exceptional.AutBound](https://github.com/mahdi-jfri/MarotiOrdersOfPrimitiveGroups/blob/024b9e6b063e6f74f60025cf52f70a0578f1eca0/Maroti/Exceptional/AutBound.lean#L38-L568) keeps lines 38–391, 400–451, 477–511, 526–568. Original file SHA-256 is `424ce342e7402361f89b71ed48db0137880a809dae94156698e5724299257ff5`.

The large Ree group uses the characteristic-two isomorphism between the projective and special linear groups of degree two. The Suzuki argument uses the point action and the stabilizer of its distinguished point. These excerpts retain the original proofs and omit results on Borel subgroups that the two arguments do not call.

- [CFSG.Walter.PSL2Facts.Even](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/Walter/PSL2Facts/Even.lean#L8-L70) keeps lines 8–28, 67–70. Original file SHA-256 is `85368975553dec34c583871ee2457967e1e33169e86c6d97aec8fdfddc59476f`.
- [CFSG.LocalAnalysis.ShultStronglyClosedTI.SuzukiModelPointStructureTransport](https://github.com/AxiomMath/CFSG/blob/b78a4e29973b8eaa19bd9f951f597338d80ff356/CFSG/LocalAnalysis/ShultStronglyClosedTI/SuzukiModelPointStructureTransport.lean#L9-L107) keeps lines 9–107. Original file SHA-256 is `9541ec905075c81624fa8bdb85bbdec756c8aa78a249cb391b856d88325f08bd`.

Both excerpts narrow the imports and close the retained sections. The Suzuki excerpt also drops an unused namespace opening.
