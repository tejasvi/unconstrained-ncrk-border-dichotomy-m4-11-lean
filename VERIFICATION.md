# Verification summary (release copy, version 5)

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`) in the 146 Lean files (comments excluded) | 0 |
| Final build `build_final`: modules with exit code 0 | 146/146 |
| Compiler output (errors or warnings) of the 141 library modules | none (non-empty outputs: `PaperVICheck_AxBorderDelta0.out`, `PaperVICheck_AxBorderTable.out`, `PaperVICheck_AxEveryField.out`, `PaperVICheck_AxNoNamedInput.out`, `PaperVICheck_AxPaperVI.out`, the `#print axioms` output) |
| `#print axioms` lines in the 5 check modules within `[propext, Classical.choice, Quot.sound]` (exactly these three: 251; a proper subset or none: 45) | 296/296 |
| Lean files whose SHA-256 equals the hash recorded by the build (`build_final/SOURCES.sha256`) | 146/146 |
| Internal paths or host names anywhere in the release | 0 |

## Byte identity

- (a) Unchanged from the released version-4 tree (10.5281/zenodo.25546504): 144/144 files byte-identical (no version-4 file changed or missing).
- (b) No new included files; the files included from the Paper VII Lean record v2 (10.5281/zenodo.25511722) are those of version 4, unchanged.
- (c) New files: `PaperVI/EveryField.lean`, `PaperVICheck/AxEveryField.lean`.
- Check modules: the check modules of versions 1–4 are unchanged (in (a)); the new check module is in (c).

The files included from the Paper VII Lean record, version 2 (Zenodo `10.5281/zenodo.25511722`), with the path of
the identical file there:

| File | SHA-256 |
|---|---|
| `lean/PaperIII/Alt3.lean` | `f976e4186782670cb46e60cdcad23237c1064ffaf79a4ca94f25125948892583` |
| `lean/PaperIII/Alt3Class.lean` | `e295d53ebdd0685b7d0bd7641c770e276f568903200e776c2cb617736a35e93c` |
| `lean/PaperIII/AnyField.lean` | `8610915405da559e4bd4f0cccd9e2f6cd33ede933d927cc010c28d3dc5559c06` |
| `lean/PaperIII/Blocks.lean` | `41e91a0dcbb336e1ae0a192c4d920fd03d1b03f19a5b28d90b0b2fb34f1eeb0b` |
| `lean/PaperIII/CompBlocks.lean` | `9267f623422dd419d8cc3a67ac41e398ba7092f82292bd4808246a6b1629c71a` |
| `lean/PaperIII/Defs.lean` | `0d9144651a2783e7a067be2235bdd857db417531d61ddbc1ac160976c78d08a6` |
| `lean/PaperIII/DeltaM.lean` | `74303946f239fb3fde2210428498ebd4bd3668ca8cfdbdc2e0a444a0a55647bf` |
| `lean/PaperIII/FinalForms.lean` | `02e2fbb586454cbbd9a4770f4e82b58a0fd212d9c68b8f8593cc0bb0b2ef0fd3` |
| `lean/PaperIII/Generic.lean` | `5adac15eeca726ccc1f83e5e079a8ac514ca0507383154bcbcdfdf21b6d6001f` |
| `lean/PaperIII/H12.lean` | `17c0ef248689f4cf10968da85bf6da64e77b42080c5f5e1b0edabb1fb85d60cf` |
| `lean/PaperIII/HigherId.lean` | `2c2c69607ade163cc0ca53b1dae6f7e0c1a5715e5b9226e7772815b1ae100626` |
| `lean/PaperIII/ILog.lean` | `90bbfac894328fdae894bacda1c312e2fba1fa36875b72edf5328ecd302bbad4` |
| `lean/PaperIII/Lemma34.lean` | `fd0dceeef986ba71b582351a04e5b4572fab7289a3a886352bc0d32b436c6a53` |
| `lean/PaperIII/Lemma41.lean` | `0eacff814159928c3f4e0f7f984e7da90d43e25e97e806aab6a30636dcbc9e4b` |
| `lean/PaperIII/Lemma41Three.lean` | `37f393629e5fb84c526369d515872bcfaa6134a956b25be34839a13f66ae24cc` |
| `lean/PaperIII/Lemma41Two.lean` | `6574738d55452394accda114eeb75df9b6f76ac5619dfddf92daa6a4b7d67d6a` |
| `lean/PaperIII/Lemma42.lean` | `6097c069a8e8f5ebbccbfed54f75fd6cefd13eb74a9cac8b75165bfa882bdf31` |
| `lean/PaperIII/LinSpace.lean` | `fbb35bddcf2573bd817138ea6b04ed053f016e21d5d7c94459a746fc333c340f` |
| `lean/PaperIII/LogGap.lean` | `899da70993206c17b5e93ea5eb28f90639ad148364631b1093d4c102c2c5f9a8` |
| `lean/PaperIII/MFour.lean` | `f7056415830ea6ed0bc7a902460f3e0abea9db98bda0caf6eef0cd6afc014575` |
| `lean/PaperIII/NormalForm.lean` | `3e93da11bb4b15f711c2b8064adbf7abce0f0c03b2e6bc27c37c803abe4337d1` |
| `lean/PaperIII/Prop33.lean` | `d8a195d7f41cce7068d3c3a8611a2b7f3f546cdb10c054468e39ea3103ee23bd` |
| `lean/PaperIII/Prop35.lean` | `474d26bb778ecbf2a8ad31f8b70a8044f70c00c5f89f9cc9ec446da76c239466` |
| `lean/PaperIII/Prop35Eight.lean` | `cd1994b45183d8ccb7d6f1f6cf25d982826c930e9782c040d6b2e6b74a5d14ca` |
| `lean/PaperIII/SliceRank.lean` | `1bbed927e8918ce1907a3358b228c54044f868f07d4572466e6037fc0c546f53` |
| `lean/PaperIII/SuperLogSpaces.lean` | `15ad5a6f26d15e17d9919b0c7e59ed56f090952f96e3f5f612574e7469a5b900` |
| `lean/PaperIII/Thm12One.lean` | `5d1117e67626269696aa479e2a66000d1c9d1df35a3acb36d9df6aa9297035b3` |
| `lean/PaperIII/Thm12Three.lean` | `716a16af583cb5bf803ce5174ea8bc708d943d15e7a0e062f40e4ffd41296a8c` |
| `lean/PaperIII/Thm12Two.lean` | `085dd127368d875a5cc8878b8bcf248e77875bc5caa1482d252573a33353910a` |
| `lean/PaperIII/TowerBounds.lean` | `a16d735e4ac151837ab5c8854e8abdc9e65c5d242dfe1c227115dd2ddffa5207` |
| `lean/PaperIII/Transpose.lean` | `d28df496d903687c6c4a7b6124ad7a7d751ff93ac6c372a2292885f2dd25b446` |
| `lean/PaperVII/Adapt.lean` | `66728678d67a6de1654303252aa15be23b59758634b195ed0076ffdb5af457b1` |
| `lean/PaperVII/Laurent.lean` | `8b49ee5b0d62c8f52f262e6676f2b7c2f5fe2323bc3bc651d5ed14a8d5c4f443` |
| `lean/PaperVII/LogArith.lean` | `418657a7fbd0c15d4a8aa6727dbe4e5750dd6160450d63a3caaad1749c7f874c` |
| `lean/PaperVII/MasterAbs.lean` | `d9ff191cecb7cb85ee2b8020f911d9ca033d4030854731477a8fd1ad391669f5` |
| `lean/PaperVII/MasterAbs1.lean` | `e6356343f3d370fb84dc77bdded389425b8a4b5d7c59bebc5953d2367be31c36` |
| `lean/PaperVII/MasterAux.lean` | `b7efbfd94b932710b6a9eacd5e38de23d3822987015b784ca1a8d59537f784fb` |
| `lean/PaperVII/MasterBlk.lean` | `9805156b18354e6180e8608e87d9731dfbbc09209890ae3992467b1789fecffc` |
| `lean/PaperVII/MasterPencil.lean` | `dccfac936e2bfd4aba51de97ef8b53288c1484660c500ed18ad0f909b391e7b6` |
| `lean/PaperVII/MasterPt.lean` | `97844543d36cdc7b7677521ed0ddda1f474b21a9a51d288d56bf0e423457b767` |
| `lean/PaperVII/MasterSchur.lean` | `686fa8d937d2cc2f0ed6bf301afa37a871bec2a01ec2919fee81adc4ebfe6b9e` |
| `lean/PaperVII/PaperIIIBase.lean` | `9b777fc4f9358a98cf982936bceb840409ea16742f92ac5921bb9bb281e459e1` |
| `lean/PaperVII/SmallRanks.lean` | `f78626df4734c82aea7470994fa7b6fbe542fbc6f6867e80f0a2bc5b873ff62f` |
| `lean/PaperVII/Statements.lean` | `6089b305022fe3ebefb2081eb3d5a1f4d84c5a65a46d239165d3b15acc71ec19` |
| `lean/PaperVII/Step1.lean` | `703621c7f9938ea77f245ab1b15f7598b2a307d45764e89a50798d039583dce1` |
| `lean/PaperVII/Step2.lean` | `d1cf163f797909330e6e6ec2bf2ded59341c59b296ed3d7da5d86c33e7cba941` |

## Lean sources (31506 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/Bridge/Iface.lean` | 31 | `f7c546c2747b4e76bb64adf2be0ea1baaaf2531bb44eba66e515d83b9e6cd8ec` |
| `lean/Bridge/Mmax.lean` | 158 | `1b35e006537a56d8fd43a03db0aa63e9c05a03d78d4e5cad4b5e02bc3563aa9d` |
| `lean/MLNC/Alt3Syz.lean` | 153 | `7916940ab6a78dea43d7bdde5894d28fe07d044c4a39516f607cfc0a4b567b69` |
| `lean/MLNC/Blowup.lean` | 175 | `5fc30bc7e5efb583776075d7cb9414ce7e2cd849ced15a91ce30cdd16bd16016` |
| `lean/MLNC/CrOne.lean` | 196 | `df868c0f7c3317291f061e137880bc381c528a3bb35ab958e362d940f2d9db4c` |
| `lean/MLNC/CrOneAux.lean` | 312 | `77506545c60e05301a82d692db4d2ffd047db54403720b4bfc9c55261b51e461` |
| `lean/MLNC/Dim3Exact.lean` | 340 | `a4fba6f6efee234caebbedd1284144772faad91f6eda4ea2e11528d23f340fb0` |
| `lean/MLNC/FieldInv.lean` | 139 | `d36787b1bfb4b1298ffbf69f526f74c15b050ccf72d854aff04ed9eeda6596b1` |
| `lean/MLNC/FieldInvA.lean` | 241 | `43bf60370adfff82f5014dd8448af234d909b93602d385642bb43f47754b5790` |
| `lean/MLNC/FieldInvB.lean` | 134 | `c7b98c8d982eba39de5791717936db60eee413fc21ab6718e00e97428e223a91` |
| `lean/MLNC/HigherId.lean` | 210 | `e56c0795d4d5ff9bb4c2083f02f16975a08f431c2416c470e29aed2b449a87dd` |
| `lean/MLNC/HigherId2.lean` | 262 | `260696efa0fceb7631052a2f15bc0555fb9022c81b941c7c57e40e393fb42563` |
| `lean/MLNC/Kron.lean` | 112 | `fb6ea32014ca175a93e69c6ba7d915465f8de05378fd999175e9c5c58be6c433` |
| `lean/MLNC/Main.lean` | 54 | `17d2a01fdf987e6e942d65b4e5444d3c8f3390a990cca1c6a86f1ce1ad9b1b85` |
| `lean/MLNC/Popcount.lean` | 278 | `5957a06cedea1c56fe113e8b65495b5d254856121ae969487d65217046525ff2` |
| `lean/MLNC/PopcountF.lean` | 100 | `cf81994640d750b818f4377c3e1b7cf28bc975035482154384d9b6ec21e31241` |
| `lean/MLNC/PrAccount.lean` | 624 | `79970bef20ae6dc5444e9fcd14ef0a1e916464bd1159e46e35f64c0531bc4239` |
| `lean/MLNC/PrCons.lean` | 359 | `89b4ca97c00f23bb1d4d6cb212fccd41ec4a4a24b211da05b05ca3e5d71b4030` |
| `lean/MLNC/PrConv.lean` | 198 | `9b8e41b6cbebb97697ec9f8b0218cbdcdf048bcb71056969ea3c475dc3d19835` |
| `lean/MLNC/PrConvAux.lean` | 184 | `271100a71fefcd6dd793827c9287540162c2141d1e14e5ce5a96cdcd4e63244e` |
| `lean/MLNC/PrIface.lean` | 154 | `905cae370c614ae873e32b7c8493660308ca57ebaa301eee5b32ebcfd2f6060c` |
| `lean/MLNC/PrPoly.lean` | 286 | `2042fd9168588b2c747cfe960e3c6628c0710ae3bf5a5b2db8d83dc567c875ea` |
| `lean/MLNC/PrPolyAux.lean` | 165 | `16bda09b135c98c3582b971f353e62536ccb12ff9737285ce672842eb5a636d5` |
| `lean/MLNC/PrReduce.lean` | 354 | `8f4d4e1af74a556c12e4b25de79e07f9d099360e6eebf860ad3431213ed7e542` |
| `lean/MLNC/PrShift.lean` | 191 | `ea7e9eef2934024694509f7d9cd67740617f948fe17218afecbe418daa6a2871` |
| `lean/MLNC/PrUbMain.lean` | 26 | `98104c6bcb5cc3b0af3f16b347a2e75029d949324e713350bf1c781a53f7bd10` |
| `lean/MLNC/Spec.lean` | 111 | `37b299501ba14f5a4815fb99d649da52924980c046be2b576d01957f1d4ce2fe` |
| `lean/MLNC/Spec2.lean` | 29 | `7551a58b38f00f071a4f93566c30e6491c0f8af2ef14000e9986b3931c445d99` |
| `lean/MLNC/Spec3.lean` | 30 | `fd37750760385939fa84aace84e906190f04d8c729221ce97b6159f0e75c9738` |
| `lean/MLNC/Spec4.lean` | 26 | `9aada61a17609777df4b67f04cba9a2207bfdadd58579a44244b89c7960785bf` |
| `lean/MLNC/Spec5.lean` | 21 | `60d7bad822513aba42df1873b51c2d235533a64b0a0810ac4334e45e6d0354ed` |
| `lean/MLNC/Spec6.lean` | 29 | `6ec2bf835093b17dc0e510faf52e43b80fa9be3deacea340007d36a721ad2659` |
| `lean/MLNC/Spec7.lean` | 33 | `c63df07058b292ed1e46bf2b95edbd273a7ab58157aa705288f21b4f48fffbd6` |
| `lean/MLNC/Spec8.lean` | 25 | `2f1f47922eea7f151c28596db80b3211f3ffae26d148f056a2bb9824989f0bd3` |
| `lean/MLNC/Spec9.lean` | 48 | `177dcc213f996ded4815d749222d8b13f23bdce30d1bdbdb6a350cefc0230895` |
| `lean/MLNC/TightRanks.lean` | 147 | `926613f2807b2a46acae9b3e04351ea0ef8f1912eeda542a8d186191c4de5d14` |
| `lean/MLNC/TightSup.lean` | 172 | `9da3928a4480ec4d677e3797d579f79e65cdf1453a8afcbad271758caaff7aac` |
| `lean/MLNC/Toeplitz.lean` | 479 | `16be30d4b1783367f913d0bbf5a72987b6a2c0a8e11dc2e91d8cd83e577cc919` |
| `lean/MLNC/Wedge.lean` | 237 | `a7b7b9c2b887953b2da66f4628c1bffbcf585b0ab4fe5b832eeaa0d6810bbbf7` |
| `lean/PaperIII/Alt3.lean` | 180 | `f976e4186782670cb46e60cdcad23237c1064ffaf79a4ca94f25125948892583` |
| `lean/PaperIII/Alt3Class.lean` | 689 | `e295d53ebdd0685b7d0bd7641c770e276f568903200e776c2cb617736a35e93c` |
| `lean/PaperIII/AnyField.lean` | 412 | `8610915405da559e4bd4f0cccd9e2f6cd33ede933d927cc010c28d3dc5559c06` |
| `lean/PaperIII/Blocks.lean` | 213 | `41e91a0dcbb336e1ae0a192c4d920fd03d1b03f19a5b28d90b0b2fb34f1eeb0b` |
| `lean/PaperIII/CompBlocks.lean` | 190 | `9267f623422dd419d8cc3a67ac41e398ba7092f82292bd4808246a6b1629c71a` |
| `lean/PaperIII/Defs.lean` | 49 | `0d9144651a2783e7a067be2235bdd857db417531d61ddbc1ac160976c78d08a6` |
| `lean/PaperIII/DeltaM.lean` | 246 | `74303946f239fb3fde2210428498ebd4bd3668ca8cfdbdc2e0a444a0a55647bf` |
| `lean/PaperIII/FinalForms.lean` | 95 | `02e2fbb586454cbbd9a4770f4e82b58a0fd212d9c68b8f8593cc0bb0b2ef0fd3` |
| `lean/PaperIII/Generic.lean` | 174 | `5adac15eeca726ccc1f83e5e079a8ac514ca0507383154bcbcdfdf21b6d6001f` |
| `lean/PaperIII/H12.lean` | 225 | `17c0ef248689f4cf10968da85bf6da64e77b42080c5f5e1b0edabb1fb85d60cf` |
| `lean/PaperIII/HigherId.lean` | 221 | `2c2c69607ade163cc0ca53b1dae6f7e0c1a5715e5b9226e7772815b1ae100626` |
| `lean/PaperIII/ILog.lean` | 138 | `90bbfac894328fdae894bacda1c312e2fba1fa36875b72edf5328ecd302bbad4` |
| `lean/PaperIII/Lemma34.lean` | 358 | `fd0dceeef986ba71b582351a04e5b4572fab7289a3a886352bc0d32b436c6a53` |
| `lean/PaperIII/Lemma41.lean` | 77 | `0eacff814159928c3f4e0f7f984e7da90d43e25e97e806aab6a30636dcbc9e4b` |
| `lean/PaperIII/Lemma41Three.lean` | 400 | `37f393629e5fb84c526369d515872bcfaa6134a956b25be34839a13f66ae24cc` |
| `lean/PaperIII/Lemma41Two.lean` | 363 | `6574738d55452394accda114eeb75df9b6f76ac5619dfddf92daa6a4b7d67d6a` |
| `lean/PaperIII/Lemma42.lean` | 378 | `6097c069a8e8f5ebbccbfed54f75fd6cefd13eb74a9cac8b75165bfa882bdf31` |
| `lean/PaperIII/LinSpace.lean` | 299 | `fbb35bddcf2573bd817138ea6b04ed053f016e21d5d7c94459a746fc333c340f` |
| `lean/PaperIII/LogGap.lean` | 125 | `899da70993206c17b5e93ea5eb28f90639ad148364631b1093d4c102c2c5f9a8` |
| `lean/PaperIII/MFour.lean` | 183 | `f7056415830ea6ed0bc7a902460f3e0abea9db98bda0caf6eef0cd6afc014575` |
| `lean/PaperIII/NormalForm.lean` | 166 | `3e93da11bb4b15f711c2b8064adbf7abce0f0c03b2e6bc27c37c803abe4337d1` |
| `lean/PaperIII/Prop33.lean` | 720 | `d8a195d7f41cce7068d3c3a8611a2b7f3f546cdb10c054468e39ea3103ee23bd` |
| `lean/PaperIII/Prop35.lean` | 576 | `474d26bb778ecbf2a8ad31f8b70a8044f70c00c5f89f9cc9ec446da76c239466` |
| `lean/PaperIII/Prop35Eight.lean` | 477 | `cd1994b45183d8ccb7d6f1f6cf25d982826c930e9782c040d6b2e6b74a5d14ca` |
| `lean/PaperIII/SliceRank.lean` | 245 | `1bbed927e8918ce1907a3358b228c54044f868f07d4572466e6037fc0c546f53` |
| `lean/PaperIII/SuperLogSpaces.lean` | 142 | `15ad5a6f26d15e17d9919b0c7e59ed56f090952f96e3f5f612574e7469a5b900` |
| `lean/PaperIII/Thm12One.lean` | 97 | `5d1117e67626269696aa479e2a66000d1c9d1df35a3acb36d9df6aa9297035b3` |
| `lean/PaperIII/Thm12Three.lean` | 418 | `716a16af583cb5bf803ce5174ea8bc708d943d15e7a0e062f40e4ffd41296a8c` |
| `lean/PaperIII/Thm12Two.lean` | 128 | `085dd127368d875a5cc8878b8bcf248e77875bc5caa1482d252573a33353910a` |
| `lean/PaperIII/TowerBounds.lean` | 247 | `a16d735e4ac151837ab5c8854e8abdc9e65c5d242dfe1c227115dd2ddffa5207` |
| `lean/PaperIII/Transpose.lean` | 154 | `d28df496d903687c6c4a7b6124ad7a7d751ff93ac6c372a2292885f2dd25b446` |
| `lean/PaperIV/Cdq.lean` | 217 | `e9434abf7b15cb0ee9d132faa278f3e9d90db10493cbf86f64652f539d9e6ec4` |
| `lean/PaperIV/H12.lean` | 290 | `20e972df7f2a8eb9003692529170c6f752e34ef6d8b6b98b9beb3d9a67ab53dc` |
| `lean/PaperIV/M9.lean` | 107 | `c94de6052c46df4b3ada6eecb435690a2490ee34fbe56c54e7252207543e2318` |
| `lean/PaperIV/MultilinDefs.lean` | 313 | `06249c4aa231da33a1b016a77826409fecc43136709ad4cc56bbcfdc2f3872db` |
| `lean/PaperIV/Nonvanish.lean` | 149 | `152947fa164a311cfbd65632a8915b6af35e87667ef98d261baffb51de8aa6a6` |
| `lean/PaperIV/RankMinor.lean` | 136 | `9bd96902784af5f1943aa65b639e179c0c5741698793b2d83aa76f45a53dd623` |
| `lean/PaperIV/Rig4A.lean` | 121 | `df0ea65e4e7103bd71271e20eb63de1d92ad5a2b6a17d1925fc74064f1767ee9` |
| `lean/PaperIV/Rig4B.lean` | 133 | `c575d5d0435aa93bbd85e0a98ce5c42afc5ef4aa01550802f7fd4ad78f92a1dc` |
| `lean/PaperIV/Rig4C.lean` | 231 | `a1333be52a3084250b3f126b9d3c800f7b6c404c7c03c98ff2146e270da868d0` |
| `lean/PaperIV/Rig4D.lean` | 319 | `6b68417470f9520b7f2ed85984ac9dc0066b1320a50f5b132eb44df6bae5d1bc` |
| `lean/PaperIV/Rig4Dual.lean` | 152 | `166224bb6c5be4f088363f22186a476e1a38ca5cb986be244c325470ba39be73` |
| `lean/PaperIV/Rig4E.lean` | 145 | `65e8f6d510f2f161ff0cbb128273aeff6f9dce6e430645b3a83cb74bb1f02fdf` |
| `lean/PaperIV/Rig4F.lean` | 229 | `73b1dfb62259d7156a5587d115853256e976a02502500844a5ebfc72f688e4a7` |
| `lean/PaperIV/Rig4Final.lean` | 87 | `a223da9a886903022ac3fa9fa84eca6290537f5a17d74a6b8bbcdf152af07abe` |
| `lean/PaperIV/Rig4Gen.lean` | 140 | `006f410f85bc27e8a3bb904bb0bd85a1e00ed0abfb07ad80d4a0e49e18f74f8e` |
| `lean/PaperIV/Rig4Infra.lean` | 86 | `46a702dc87f91b30977e1b266a52a3b969cbd751f33ea11d5d9b0f652c42c321` |
| `lean/PaperIV/Rig4Lin.lean` | 59 | `c7ff9e9f7a5e6b15695a3239510be7d576f190359fd9045b4ba5fd7507a44801` |
| `lean/PaperIV/Rig4M9.lean` | 144 | `9b46a7aa6ac3f7e4395b9bd45304ac44a97d38b23a3319956eff4b3018e9c801` |
| `lean/PaperIV/Rig4M9a.lean` | 151 | `90089be802afec832c7b68dc24d5b64842ea8ac8d3ad2396282c43d5d05842b1` |
| `lean/PaperIV/Rig4RPQ.lean` | 106 | `f21fd75a7aeef5da9a7d4cdaf8b27c467daebe51544b1960f03ee040c6d91890` |
| `lean/PaperIV/Table2.lean` | 229 | `6293f9437f230285aca9be7c48fc4512e286309501e5c111fe246f1c46eaaad8` |
| `lean/PaperIV/Thm13PR.lean` | 134 | `366f1b1cad14c3a702281b99cc9628c6e7ea9f27dfd62689a38839eedbe4553d` |
| `lean/PaperIV/Thm13Part1.lean` | 229 | `7583a7135e339f22e461bf0364a2b2861143f8605c1081f2c4a1f6eb507baaad` |
| `lean/PaperIV/Thm13Part2.lean` | 346 | `fcc8fa06bc3a2f883bdc129e76f0f6b9820c2e74ee6ae1a2dfbc7d5e04f353c4` |
| `lean/PaperVI/AnyFieldSR.lean` | 56 | `8649676854ef6f0fdf452d98a00c794552e18b087c32b380b69956a72e535c2e` |
| `lean/PaperVI/BorderDelta0.lean` | 449 | `2c4f8004d1ef0e12d854f437b51922c2cdf64731d0daf50f93a50b6176d66687` |
| `lean/PaperVI/BorderPoly.lean` | 605 | `cfd442cb4bd6621c8746b6eceeebd11c77c520fc9491082b5cf4080511dd706f` |
| `lean/PaperVI/BorderTable.lean` | 150 | `8246a34fff8fd2d15e36a044a822fe24247106fe07d5008950b7cf4a5af8d3bd` |
| `lean/PaperVI/CompIneq.lean` | 364 | `213e39c0a5e59e1b46d52f9b31292bb4254e701736a5fa2c40013ba4be87f719` |
| `lean/PaperVI/Core9.lean` | 214 | `9e58c18ef73dd31816ae4b0ba04e051930fa1719200e96f95c50835fc2a1a8c7` |
| `lean/PaperVI/EveryField.lean` | 221 | `c6b44c2662950b3afa5ff8eb5eee9622848febbd7402b3bcc152772026132101` |
| `lean/PaperVI/Exact1213.lean` | 87 | `cf83ee5f2c5186fbf9d7db5b697214b5b70ac705d548fe057591c92604c0551e` |
| `lean/PaperVI/GenCases.lean` | 421 | `e85b5e24126a0eea916b44aeac600d5f9f2195aff12beb6ec45367208c0f6598` |
| `lean/PaperVI/H13.lean` | 174 | `cc1270c2665d05e37c7111e561ef000ea86b15459600c886c7077c313aba1584` |
| `lean/PaperVI/H17.lean` | 193 | `91261a1652b555e0111702ae863c32c926cca74441f3e4b4358ceea52a93912a` |
| `lean/PaperVI/InstCert.lean` | 130 | `955a63f112cdc1373a6ba554d72583f7468b2c3ddcac54a813866bd60843ecd1` |
| `lean/PaperVI/Instanton.lean` | 307 | `e1842c3af7d91f4dbe0832136e7e37cb9510e77fc257b2d28180cd777b242828` |
| `lean/PaperVI/Lower.lean` | 365 | `2dcce209967432018d3dfa0ae50fd46e2f9db33ebe5c9224d966ef0d468e7969` |
| `lean/PaperVI/M11QFacts.lean` | 377 | `36775fed79bb532baf00eda3a8a8df7a93542f06c60166c91aed672ba25ba290` |
| `lean/PaperVI/M11Upper.lean` | 284 | `fd1655530cc27ae4dfeeef103cb30a5308215fd7b0aa1e6b8bae145f653aaccc` |
| `lean/PaperVI/NoNamedInput.lean` | 167 | `f15086f8150d73a1937dc44e1530d45cf6888c788be7b9bfd5764412152f766d` |
| `lean/PaperVI/Reduction.lean` | 363 | `dc6ee9ebeaa5d0c7618ad7d73e9145e77718bbc122830e2d5ffa1f3ecf073dd1` |
| `lean/PaperVI/Residual.lean` | 406 | `3739165fa480870cbd6151b1eb0b6633867c06c1cc46c7402aaa81619c60b5ea` |
| `lean/PaperVI/Seven.lean` | 499 | `3d9079603d069583551bcc102393d4763155e5fabadfbe605e417a4be68b4dfc` |
| `lean/PaperVI/Span.lean` | 404 | `ff36228712d9dc847b9fa528b714a3e320ba2c79dee1d58b73f980a9e41e8e47` |
| `lean/PaperVI/Statements.lean` | 92 | `d55ebc94def13fe7844e95c2fd0432ddffd13a0387faba7a5927048a665ae1b0` |
| `lean/PaperVICheck/AxBorderDelta0.lean` | 76 | `07f3415d110f8e9f33aa99f4e0c011c80ff8f3c7435c9d97e5fa11b059bf3b59` |
| `lean/PaperVICheck/AxBorderTable.lean` | 22 | `66ed1830b8def58aef289d8539eff3109e0fc6c9c6ee44a3bc341b52e72ff758` |
| `lean/PaperVICheck/AxEveryField.lean` | 18 | `b52d7b76e7a5e6fc5219267f5ab2b4722f89e05db83a1d9c3996406932d69016` |
| `lean/PaperVICheck/AxNoNamedInput.lean` | 47 | `781607fad007cc73a70911da0a6f52ea062ef7cf02d8b0bd51f9432cb0692a0e` |
| `lean/PaperVICheck/AxPaperVI.lean` | 181 | `66a50d1faed12ee7a1686243de13ac92b43d6ae26d14a426a65fb9fe29873aa7` |
| `lean/PaperVII/Adapt.lean` | 111 | `66728678d67a6de1654303252aa15be23b59758634b195ed0076ffdb5af457b1` |
| `lean/PaperVII/Laurent.lean` | 302 | `8b49ee5b0d62c8f52f262e6676f2b7c2f5fe2323bc3bc651d5ed14a8d5c4f443` |
| `lean/PaperVII/LogArith.lean` | 145 | `418657a7fbd0c15d4a8aa6727dbe4e5750dd6160450d63a3caaad1749c7f874c` |
| `lean/PaperVII/MasterAbs.lean` | 283 | `d9ff191cecb7cb85ee2b8020f911d9ca033d4030854731477a8fd1ad391669f5` |
| `lean/PaperVII/MasterAbs1.lean` | 189 | `e6356343f3d370fb84dc77bdded389425b8a4b5d7c59bebc5953d2367be31c36` |
| `lean/PaperVII/MasterAux.lean` | 62 | `b7efbfd94b932710b6a9eacd5e38de23d3822987015b784ca1a8d59537f784fb` |
| `lean/PaperVII/MasterBlk.lean` | 117 | `9805156b18354e6180e8608e87d9731dfbbc09209890ae3992467b1789fecffc` |
| `lean/PaperVII/MasterPencil.lean` | 123 | `dccfac936e2bfd4aba51de97ef8b53288c1484660c500ed18ad0f909b391e7b6` |
| `lean/PaperVII/MasterPt.lean` | 298 | `97844543d36cdc7b7677521ed0ddda1f474b21a9a51d288d56bf0e423457b767` |
| `lean/PaperVII/MasterSchur.lean` | 332 | `686fa8d937d2cc2f0ed6bf301afa37a871bec2a01ec2919fee81adc4ebfe6b9e` |
| `lean/PaperVII/PaperIIIBase.lean` | 56 | `9b777fc4f9358a98cf982936bceb840409ea16742f92ac5921bb9bb281e459e1` |
| `lean/PaperVII/SmallRanks.lean` | 337 | `f78626df4734c82aea7470994fa7b6fbe542fbc6f6867e80f0a2bc5b873ff62f` |
| `lean/PaperVII/Statements.lean` | 264 | `6089b305022fe3ebefb2081eb3d5a1f4d84c5a65a46d239165d3b15acc71ec19` |
| `lean/PaperVII/Step1.lean` | 142 | `703621c7f9938ea77f245ab1b15f7598b2a307d45764e89a50798d039583dce1` |
| `lean/PaperVII/Step2.lean` | 193 | `d1cf163f797909330e6e6ec2bf2ded59341c59b296ed3d7da5d86c33e7cba941` |
| `lean/TensorRanksII/NcrkBlock.lean` | 184 | `87a5b5180816724bcec91a93577bc9a2f32ab340a5f27dc9fa315d9ab7433c47` |
| `lean/TensorRanksII/NcrkDefs.lean` | 173 | `66aaa64770a9b6ec238332aacaf147a738fc2407478df6e17a7e330eea83c427` |
| `lean/TensorRanksII/NcrkG.lean` | 150 | `fe80de33badb5b8aee05637252f5e04c823953c05fd0fd7daea8267a285eae85` |
| `lean/TensorRanksII/NcrkGBound.lean` | 212 | `041679daa5dd6bd5d8269df493b9987b68337414868426b9d506efc2dd8b2694` |
| `lean/TensorRanksII/NcrkPopcount.lean` | 123 | `1efbe8f2cdaf4e0f8e0f1eeb156ae62bac8c87c43eca0d0492a48aa127ee7108` |
| `lean/TensorRanksII/NcrkRank2.lean` | 443 | `2493a99b0f702043d95562022d6650e32ab8e038a38a2bb69542c5e0d1e9eaa2` |
| `lean/TensorRanksII/NcrkRank2Prim.lean` | 442 | `f6a1c6424908b3466f39e5ce274b286192216cd1bb474e301ab8132fc49e5f32` |
| `lean/TensorRanksII/NcrkRank2Struct.lean` | 295 | `da2b795ebe617254a6faf383d38631fa098ae4b21d5958ba527ec14e47e21d0d` |
| `lean/TensorRanksII/NcrkRec.lean` | 196 | `a4f318c249ccbe3dc8c6c35d29ad48431a5e635a2210c7fd00c5aa931198a62f` |
| `lean/TensorRanksII/NcrkTransport.lean` | 201 | `09f9b1e6e2fafd8d28b50f0b77b49bd24c81785c7824f500880b198bc93e0f31` |

## Build procedure

Each file was compiled once all its imports were compiled, at most four files at a time (`lean/BUILD_ORDER.txt` lists
a dependency order in waves), with
`lean -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1 -o <olean> -i <ilean> <file>`
(Lean `v4.35.0`), with `LEAN_PATH` = a prebuilt Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` and its
dependency packages, followed by a new, initially empty olean directory. `build_final/RESULTS.txt` records, per
module, the exit code; `build_final/SOURCES.sha256` the SHA-256 of the compiled sources; `build_final/<module>.out`
is the compiler output (empty when there were no messages).

`audits/*.md` and `build_final/` are redacted copies (build host removed). The Lean sources are byte-identical to
the sources whose hashes the build recorded. `LICENSE` is the Apache-2.0 text.
