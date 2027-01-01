import StarkGen.Bytecode.PaymentLanes
/-! Split-key payment constraints. Each group packs four scalar
positions in the basis 1, ξ, ξ², ξ³. Public indices follow encode_publics. -/
noncomputable section
namespace StarkGen.Bytecode.Payment.Hand
variable {E : Type} [Field E] (e : Env E)

/-! ## Schedule and initial states -/
def nodes := [hi e 4, hi e 5, hi e 6, hi e 7, hi e 8, hi e 9, hi e 10, hi e 11, hi e 12, hi e 13, hi e 14, hi e 15, hi e 16, hi e 17, hi e 18, hi e 19, hi e 20, hi e 21, hi e 22, hi e 23, hi e 24, hi e 33, hi e 34, hi e 35, hi e 36, hi e 37, hi e 38, hi e 39, hi e 40, hi e 41, hi e 42, hi e 43, hi e 44, hi e 45, hi e 46, hi e 47, hi e 48, hi e 49, hi e 50, hi e 51, hi e 52, hi e 53, hi e 54, hi e 55, hi e 56].sum
def common := [hi e 3, hi e 1, hi e 25, hi e 30].sum
def transfer := if e.bit 0 then hi e 27 else 0
def fixedBlocks := [hi e 27, hi e 28, hi e 32].sum
def withdraw := if e.bit 0 then 0 else fixedBlocks e
def recipientSalt := if e.bit 0 then hi e 32 else 0
def chunkTransfer := if e.bit 0 then hi e 28 else 0
def initial := [common e, transfer e, withdraw e].sum
def full := lo e 0 * initial e
def owner := lo e 0 * hi e 0
def node := lo e 0 * nodes e
def inLeaf := lo e 0 * hi e 4
def outLeaf := lo e 0 * hi e 33
def pairLeaf := inLeaf e + outLeaf e
def occupied := if e.bit 0 then outLeaf e else 0
def extra := if e.bit 0 then 0 else outLeaf e
def rightInit := full e + extra e
def fullNode := [full e, node e, owner e].sum
def noteFirst := [hi e 1, hi e 30, transfer e].sum
def domain := [(1095958537 : ℕ) * hi e 3, (1095958531 : ℕ) * noteFirst e, (1095958530 : ℕ) * hi e 25].sum
def lengthWord := [(10 : ℕ) * hi e 3, (22 : ℕ) * noteFirst e, (20 : ℕ) * hi e 25].sum
def domainAt := lo e 0 * domain e
def lengthAt := lo e 0 * lengthWord e
def leafFlag := inLeaf e * e.claims 0 22 + occupied e
def tweak := [(1095962629 : ℕ) * node e, (1 : ℕ) * pairLeaf e, (1095962631 : ℕ) * owner e].sum
def schedule0 := 0 + fullNode e * pack4 e.xi (e.claims 0 0) (e.claims 0 1) (e.claims 0 2) (e.claims 0 3)
def schedule1 := 0 + fullNode e * pack4 e.xi (e.claims 0 4) (e.claims 0 5) (e.claims 0 6) (e.claims 0 7)
def initialLeft := 0 + fullNode e * pack4 e.xi (e.claims 0 8) (e.claims 0 9) 0 0
def schedule2 := initialLeft e + rightInit e * pack4 e.xi 0 0 (e.claims 0 10) (e.claims 0 11)
def initialRight := 0 + rightInit e * pack4 e.xi (e.claims 0 12) (e.claims 0 13) (e.claims 0 14) (e.claims 0 15)
def header := pack4 e.xi 0 0 (domainAt e) (lengthAt e)
def schedule3 := initialRight e - header e
def schedule4 := 0 + rightInit e * pack4 e.xi (e.claims 0 16) (e.claims 0 17) (e.claims 0 18) (e.claims 0 19)
def initialLast := 0 + fullNode e * pack4 e.xi (e.claims 0 20) (e.claims 0 21) (e.claims 0 22) (e.claims 0 23)
def flags := pack4 e.xi 0 0 (leafFlag e) (tweak e)
def schedule5 := initialLast e - flags e

/-! ## Absorption and path direction -/
def chunk8 := [hi e 2, hi e 31, chunkTransfer e].sum
def chunk10 := [hi e 0, hi e 3, nodes e].sum
def chunk14 := [hi e 1, hi e 25, hi e 30, transfer e].sum
def blocks0 := [withdraw e, hi e 29, recipientSalt e].sum
def blocks6 := blocks0 e + hi e 26
def blocks8 := blocks6 e + chunk8 e
def blocks10 := blocks8 e + chunk10 e
def blocks14 := blocks10 e + chunk14 e
def absorb0 := lo e 12 * blocks0 e
def absorb6 := lo e 12 * blocks6 e
def absorb8 := lo e 12 * blocks8 e
def absorb10 := lo e 12 * blocks10 e
def absorb14 := lo e 12 * blocks14 e
def saltDomain := [(1095958535 : ℕ) * hi e 29, (1095958536 : ℕ) * recipientSalt e].sum
def salt := lo e 12 * saltDomain e
def absorbStart := 0 + absorb0 e * pack4 e.xi (e.claims 0 0) (e.claims 0 1) (e.claims 0 2) (e.claims 0 3)
def schedule6 := absorbStart e - salt e
def absorbPair6 := 0 + absorb0 e * pack4 e.xi (e.claims 0 4) (e.claims 0 5) 0 0
def schedule7 := absorbPair6 e + absorb6 e * pack4 e.xi 0 0 (e.claims 0 6) (e.claims 0 7)
def absorbPair10 := 0 + absorb8 e * pack4 e.xi (e.claims 0 8) (e.claims 0 9) 0 0
def schedule8 := absorbPair10 e + absorb10 e * pack4 e.xi 0 0 (e.claims 0 10) (e.claims 0 11)
def absorbPair14 := 0 + absorb10 e * pack4 e.xi (e.claims 0 12) (e.claims 0 13) 0 0
def schedule9 := absorbPair14 e + absorb14 e * pack4 e.xi 0 0 (e.claims 0 14) (e.claims 0 15)
def schedule10 := 0 + absorb14 e * pack4 e.xi (e.claims 0 16) (e.claims 0 17) (e.claims 0 18) (e.claims 0 19)
def schedule11 := 0 + absorb14 e * pack4 e.xi (e.claims 0 20) (e.claims 0 21) (e.claims 0 22) (e.claims 0 23)
def pathBlocks := [hi e 57, hi e 58, hi e 59, hi e 60, hi e 61, hi e 62].sum
def pathRows := [lo e 1, lo e 5, lo e 9, lo e 13].sum
def path := pathBlocks e * pathRows e
def right := path e * e.claims 0 0
def left := path e - right e
def rightBit := right e * e.claims 0 0
def direction := rightBit e - right e
def pathStart := schedule6 e + direction e
def delta0 := e.claims 1 0 - e.claims 0 1
def delta1 := e.claims 1 1 - e.claims 0 2
def delta2 := e.claims 1 2 - e.claims 0 3
def delta3 := e.claims 1 3 - e.claims 0 4
def delta4 := e.claims 1 4 - e.claims 0 5
def delta5 := e.claims 1 5 - e.claims 0 6
def delta6 := e.claims 1 6 - e.claims 0 7
def delta7 := e.claims 1 7 - e.claims 0 8
def delta8 := e.claims 1 8 - e.claims 0 9
def delta9 := e.claims 1 9 - e.claims 0 10
def delta10 := e.claims 1 10 - e.claims 0 1
def delta11 := e.claims 1 11 - e.claims 0 2
def delta12 := e.claims 1 12 - e.claims 0 3
def delta13 := e.claims 1 13 - e.claims 0 4
def delta14 := e.claims 1 14 - e.claims 0 5
def delta15 := e.claims 1 15 - e.claims 0 6
def delta16 := e.claims 1 16 - e.claims 0 7
def delta17 := e.claims 1 17 - e.claims 0 8
def delta18 := e.claims 1 18 - e.claims 0 9
def delta19 := e.claims 1 19 - e.claims 0 10
def path6 := pathStart e + left e * pack4 e.xi 0 (delta0 e) (delta1 e) (delta2 e)
def path7 := schedule7 e + left e * pack4 e.xi (delta3 e) (delta4 e) (delta5 e) (delta6 e)
def pathLeft := schedule8 e + left e * pack4 e.xi (delta7 e) (delta8 e) (delta9 e) 0
def path8 := pathLeft e + right e * pack4 e.xi 0 0 0 (delta10 e)
def path9 := schedule9 e + right e * pack4 e.xi (delta11 e) (delta12 e) (delta13 e) (delta14 e)
def path10 := schedule10 e + right e * pack4 e.xi (delta15 e) (delta16 e) (delta17 e) (delta18 e)
def lastDelta := right e * delta19 e
def path11 := schedule11 e + lastDelta e

/-! ## Value ranges, conservation and occupancy -/
def rangeRows := [lo e 0, lo e 2, lo e 4].sum
def rangeSelector := hi e 63 * rangeRows e
def boolean0 := e.claims 0 0 ^ 2 - e.claims 0 0
def boolean10 := e.claims 1 0 ^ 2 - e.claims 1 0
def boolean20 := e.claims 2 0 ^ 2 - e.claims 2 0
def boolean1 := e.claims 0 1 ^ 2 - e.claims 0 1
def boolean11 := e.claims 1 1 ^ 2 - e.claims 1 1
def boolean21 := e.claims 2 1 ^ 2 - e.claims 2 1
def boolean2 := e.claims 0 2 ^ 2 - e.claims 0 2
def boolean12 := e.claims 1 2 ^ 2 - e.claims 1 2
def boolean22 := e.claims 2 2 ^ 2 - e.claims 2 2
def boolean3 := e.claims 0 3 ^ 2 - e.claims 0 3
def boolean13 := e.claims 1 3 ^ 2 - e.claims 1 3
def boolean23 := e.claims 2 3 ^ 2 - e.claims 2 3
def boolean4 := e.claims 0 4 ^ 2 - e.claims 0 4
def boolean14 := e.claims 1 4 ^ 2 - e.claims 1 4
def boolean24 := e.claims 2 4 ^ 2 - e.claims 2 4
def boolean5 := e.claims 0 5 ^ 2 - e.claims 0 5
def boolean15 := e.claims 1 5 ^ 2 - e.claims 1 5
def boolean25 := e.claims 2 5 ^ 2 - e.claims 2 5
def boolean6 := e.claims 0 6 ^ 2 - e.claims 0 6
def boolean16 := e.claims 1 6 ^ 2 - e.claims 1 6
def boolean26 := e.claims 2 6 ^ 2 - e.claims 2 6
def boolean7 := e.claims 0 7 ^ 2 - e.claims 0 7
def boolean17 := e.claims 1 7 ^ 2 - e.claims 1 7
def boolean27 := e.claims 2 7 ^ 2 - e.claims 2 7
def boolean8 := e.claims 0 8 ^ 2 - e.claims 0 8
def boolean18 := e.claims 1 8 ^ 2 - e.claims 1 8
def boolean28 := e.claims 2 8 ^ 2 - e.claims 2 8
def boolean9 := e.claims 0 9 ^ 2 - e.claims 0 9
def boolean19 := e.claims 1 9 ^ 2 - e.claims 1 9
def boolean29 := e.claims 2 9 ^ 2 - e.claims 2 9
def valueWord := [(1 : ℕ) * e.claims 0 0, (1024 : ℕ) * e.claims 1 0, (1048576 : ℕ) * e.claims 2 0, (2 : ℕ) * e.claims 0 1, (2048 : ℕ) * e.claims 1 1, (2097152 : ℕ) * e.claims 2 1, (4 : ℕ) * e.claims 0 2, (4096 : ℕ) * e.claims 1 2, (4194304 : ℕ) * e.claims 2 2, (8 : ℕ) * e.claims 0 3, (8192 : ℕ) * e.claims 1 3, (8388608 : ℕ) * e.claims 2 3, (16 : ℕ) * e.claims 0 4, (16384 : ℕ) * e.claims 1 4, (16777216 : ℕ) * e.claims 2 4, (32 : ℕ) * e.claims 0 5, (32768 : ℕ) * e.claims 1 5, (33554432 : ℕ) * e.claims 2 5, (64 : ℕ) * e.claims 0 6, (65536 : ℕ) * e.claims 1 6, (67108864 : ℕ) * e.claims 2 6, (128 : ℕ) * e.claims 0 7, (131072 : ℕ) * e.claims 1 7, (134217728 : ℕ) * e.claims 2 7, (256 : ℕ) * e.claims 0 8, (262144 : ℕ) * e.claims 1 8, (268435456 : ℕ) * e.claims 2 8, (512 : ℕ) * e.claims 0 9, (524288 : ℕ) * e.claims 1 9, (536870912 : ℕ) * e.claims 2 9].sum
def valueCheck := e.claims 0 10 - valueWord e
def range0 := 0 + rangeSelector e * pack4 e.xi (boolean0 e) (boolean1 e) (boolean2 e) (boolean3 e)
def range1 := 0 + rangeSelector e * pack4 e.xi (boolean4 e) (boolean5 e) (boolean6 e) (boolean7 e)
def range2 := 0 + rangeSelector e * pack4 e.xi (boolean8 e) (boolean9 e) (boolean10 e) (boolean11 e)
def range3 := 0 + rangeSelector e * pack4 e.xi (boolean12 e) (boolean13 e) (boolean14 e) (boolean15 e)
def range4 := 0 + rangeSelector e * pack4 e.xi (boolean16 e) (boolean17 e) (boolean18 e) (boolean19 e)
def range5 := 0 + rangeSelector e * pack4 e.xi (boolean20 e) (boolean21 e) (boolean22 e) (boolean23 e)
def range6 := 0 + rangeSelector e * pack4 e.xi (boolean24 e) (boolean25 e) (boolean26 e) (boolean27 e)
def range7 := 0 + rangeSelector e * pack4 e.xi (boolean28 e) (boolean29 e) (valueCheck e) (e.claims 1 10)
def range8 := rangeSelector e * e.claims 2 10
def conserve := hi e 63 * lo e 6
def partialBit0 := e.claims 0 10 ^ 2 - e.claims 0 10
def partialBit1 := e.claims 0 11 ^ 2 - e.claims 0 11
def partialBit2 := e.claims 0 12 ^ 2 - e.claims 0 12
def partialBit3 := e.claims 0 13 ^ 2 - e.claims 0 13
def partialBit4 := e.claims 0 14 ^ 2 - e.claims 0 14
def partialBit5 := e.claims 0 15 ^ 2 - e.claims 0 15
def partialBit6 := e.claims 0 16 ^ 2 - e.claims 0 16
def partialBit7 := e.claims 0 17 ^ 2 - e.claims 0 17
def partialBit8 := e.claims 0 18 ^ 2 - e.claims 0 18
def partialBit9 := e.claims 1 10 ^ 2 - e.claims 1 10
def partialBit10 := e.claims 1 11 ^ 2 - e.claims 1 11
def partialBit11 := e.claims 1 12 ^ 2 - e.claims 1 12
def partialBit12 := e.claims 1 13 ^ 2 - e.claims 1 13
def partialBit13 := e.claims 1 14 ^ 2 - e.claims 1 14
def partialBit14 := e.claims 1 15 ^ 2 - e.claims 1 15
def partialWord := [(1 : ℕ) * e.claims 0 3, (2 : ℕ) * e.claims 0 4, (4 : ℕ) * e.claims 0 5, (8 : ℕ) * e.claims 0 6, (16 : ℕ) * e.claims 0 7, (32 : ℕ) * e.claims 0 8, (64 : ℕ) * e.claims 0 9, (128 : ℕ) * e.claims 0 10, (256 : ℕ) * e.claims 0 11, (512 : ℕ) * e.claims 0 12, (1024 : ℕ) * e.claims 0 13, (2048 : ℕ) * e.claims 0 14, (4096 : ℕ) * e.claims 0 15, (8192 : ℕ) * e.claims 0 16, (16384 : ℕ) * e.claims 0 17, (32768 : ℕ) * e.claims 0 18, (65536 : ℕ) * e.claims 1 2, (131072 : ℕ) * e.claims 1 3, (262144 : ℕ) * e.claims 1 4, (524288 : ℕ) * e.claims 1 5, (1048576 : ℕ) * e.claims 1 6, (2097152 : ℕ) * e.claims 1 7, (4194304 : ℕ) * e.claims 1 8, (8388608 : ℕ) * e.claims 1 9, (16777216 : ℕ) * e.claims 1 10, (33554432 : ℕ) * e.claims 1 11, (67108864 : ℕ) * e.claims 1 12, (134217728 : ℕ) * e.claims 1 13, (268435456 : ℕ) * e.claims 1 14, (536870912 : ℕ) * e.claims 1 15].sum
def partialCheck := e.claims 0 2 - partialWord e
def value0 := range0 e + conserve e * pack4 e.xi (boolean3 e) (boolean4 e) (boolean5 e) (boolean6 e)
def value1 := range1 e + conserve e * pack4 e.xi (boolean7 e) (boolean8 e) (boolean9 e) (partialBit0 e)
def value2 := range2 e + conserve e * pack4 e.xi (partialBit1 e) (partialBit2 e) (partialBit3 e) (partialBit4 e)
def value3 := range3 e + conserve e * pack4 e.xi (partialBit5 e) (partialBit6 e) (partialBit7 e) (partialBit8 e)
def value4 := range4 e + conserve e * pack4 e.xi (boolean12 e) (boolean13 e) (boolean14 e) (boolean15 e)
def value5 := range5 e + conserve e * pack4 e.xi (boolean16 e) (boolean17 e) (boolean18 e) (boolean19 e)
def value6 := range6 e + conserve e * pack4 e.xi (partialBit9 e) (partialBit10 e) (partialBit11 e) (partialBit12 e)
def value7 := range7 e + conserve e * pack4 e.xi (partialBit13 e) (partialBit14 e) (partialCheck e) 0
def spent := e.claims 0 0 - e.claims 0 1
def excess := spent e - e.claims 0 2
def balance := conserve e * excess e
def fee := e.pub 41
def feeDelta := e.claims 1 0 - e.claims 1 1
def feeDiff := feeDelta e - fee e
def feeCheck := conserve e * feeDiff e
def equations := pack4 e.xi 0 (balance e) (feeCheck e) 0
def value8 := range8 e + equations e
def inputRow := hi e 63 * lo e 9
def occupancy := e.claims 0 0 ^ 2 - e.claims 0 0
def empty := 1 - e.claims 0 0
def vacant := e.claims 0 1 * empty e
def occupancy0 := schedule0 e + inputRow e * pack4 e.xi (occupancy e) (vacant e) 0 0

/-! ## Public digests, frontier and scalar positions -/
def carry := [e.pub 21 * hi e 33, e.pub 22 * hi e 34, e.pub 23 * hi e 35, e.pub 24 * hi e 36, e.pub 25 * hi e 37, e.pub 26 * hi e 38, e.pub 27 * hi e 39, e.pub 28 * hi e 40, e.pub 29 * hi e 41, e.pub 30 * hi e 42, e.pub 31 * hi e 43, e.pub 32 * hi e 44, e.pub 33 * hi e 45, e.pub 34 * hi e 46, e.pub 35 * hi e 47, e.pub 36 * hi e 48, e.pub 37 * hi e 49, e.pub 38 * hi e 50, e.pub 39 * hi e 51, e.pub 40 * hi e 52].sum

def digest (ts : List (E × BRef × Gate)) (i : ℕ) : E :=
  let live := ts.filter fun t => gateOpen e t.2.2
  if i < 10 then (live.map fun t => t.1 * (match t.2.1 with
    | .pool b => ((pool.getD (b+i) 0 : ℕ) : E)
    | .pub b => e.pub (b+i))).sum
  else (live.map Prod.fst).sum

def publicDigest := digest e
  [(hi e 56,.pub 44,.always),(hi e 26,.pub 54,.always),(hi e 28,.pub 64,.ifOne 0),
   (hi e 31,.pub 74,.always),(hi e 53,.pub 84,.always),(carry e,.pub 94,.always)]
def emptyDigest := digest e ((List.range 20).map fun j =>
  (hi e (34+j),.pool (10*j),.ifZero (1+j)))
def frontierDigest := digest e ((List.range 20).map fun j =>
  (hi e (34+j),.pub (104+10*j),.ifOne (1+j)))
def statePack0 := pack4 e.xi (e.claims 0 0) (e.claims 0 1) (e.claims 0 2) (e.claims 0 3)
def statePack1 := pack4 e.xi (e.claims 0 4) (e.claims 0 5) (e.claims 0 6) (e.claims 0 7)
def statePack2 := pack4 e.xi (e.claims 0 8) (e.claims 0 9) 0 0
def partnerPack0 := pack4 e.xi (e.claims 0 10) (e.claims 0 11) (e.claims 0 12) (e.claims 0 13)
def partnerPack1 := pack4 e.xi (e.claims 0 14) (e.claims 0 15) (e.claims 0 16) (e.claims 0 17)
def partnerPack2 := pack4 e.xi (e.claims 0 18) (e.claims 0 19) 0 0
def publicPack0 := pack4 e.xi (publicDigest e 0) (publicDigest e 1) (publicDigest e 2) (publicDigest e 3)
def publicPack1 := pack4 e.xi (publicDigest e 4) (publicDigest e 5) (publicDigest e 6) (publicDigest e 7)
def publicPack2 := pack4 e.xi (publicDigest e 8) (publicDigest e 9) 0 0
def emptyPack0 := pack4 e.xi (emptyDigest e 0) (emptyDigest e 1) (emptyDigest e 2) (emptyDigest e 3)
def emptyPack1 := pack4 e.xi (emptyDigest e 4) (emptyDigest e 5) (emptyDigest e 6) (emptyDigest e 7)
def emptyPack2 := pack4 e.xi (emptyDigest e 8) (emptyDigest e 9) 0 0
def frontierPack0 := pack4 e.xi (frontierDigest e 0) (frontierDigest e 1) (frontierDigest e 2) (frontierDigest e 3)
def frontierPack1 := pack4 e.xi (frontierDigest e 4) (frontierDigest e 5) (frontierDigest e 6) (frontierDigest e 7)
def frontierPack2 := pack4 e.xi (frontierDigest e 8) (frontierDigest e 9) 0 0
def publicScaled0 := publicDigest e 10 * statePack0 e
def publicDiff0 := publicScaled0 e - publicPack0 e
def publicCheck0 := lo e 11 * publicDiff0 e + 0
def publicScaled1 := publicDigest e 10 * statePack1 e
def publicDiff1 := publicScaled1 e - publicPack1 e
def publicCheck1 := lo e 11 * publicDiff1 e + 0
def publicScaled2 := publicDigest e 10 * statePack2 e
def publicDiff2 := publicScaled2 e - publicPack2 e
def publicCheck2 := lo e 11 * publicDiff2 e + 0
def emptyScaled0 := emptyDigest e 10 * partnerPack0 e
def emptyDiff0 := emptyScaled0 e - emptyPack0 e
def emptyCheck0 := lo e 0 * emptyDiff0 e + publicCheck0 e
def emptyScaled1 := emptyDigest e 10 * partnerPack1 e
def emptyDiff1 := emptyScaled1 e - emptyPack1 e
def emptyCheck1 := lo e 0 * emptyDiff1 e + publicCheck1 e
def emptyScaled2 := emptyDigest e 10 * partnerPack2 e
def emptyDiff2 := emptyScaled2 e - emptyPack2 e
def emptyCheck2 := lo e 0 * emptyDiff2 e + publicCheck2 e
def frontierScaled0 := frontierDigest e 10 * statePack0 e
def frontierDiff0 := frontierScaled0 e - frontierPack0 e
def frontierCheck0 := lo e 12 * frontierDiff0 e + emptyCheck0 e
def frontierScaled1 := frontierDigest e 10 * statePack1 e
def frontierDiff1 := frontierScaled1 e - frontierPack1 e
def frontierCheck1 := lo e 12 * frontierDiff1 e + emptyCheck1 e
def frontierScaled2 := frontierDigest e 10 * statePack2 e
def frontierDiff2 := frontierScaled2 e - frontierPack2 e
def frontierCheck2 := lo e 12 * frontierDiff2 e + emptyCheck2 e
def publicAsset := e.pub 42
def assetDelta := e.claims 0 7 - publicAsset e
def inputAssetRow := hi e 2 * lo e 12
def inputAsset := inputAssetRow e * assetDelta e
def changeAssetRow := hi e 31 * lo e 12
def changeAsset := changeAssetRow e * assetDelta e
def recipientAssetRow := hi e 28 * lo e 12
def recipientAsset := recipientAssetRow e * assetDelta e
def publicAmount := e.pub 43
def amountDelta := e.claims 0 10 - publicAmount e
def amountRow := hi e 63 * lo e 2
def withdrawAmount := amountRow e * amountDelta e
def variantCheck := if e.bit 0 then recipientAsset e else withdrawAmount e
def scalarLast := changeAsset e + variantCheck e
def scalars := pack4 e.xi 0 0 (inputAsset e) (scalarLast e)
def digestLast := frontierCheck2 e + scalars e

def arithmetic : List E :=
  [occupancy0 e, schedule1 e, schedule2 e, schedule3 e, schedule4 e, schedule5 e,
   path6 e, path7 e, path8 e, path9 e, path10 e, path11 e,
   value0 e, value1 e, value2 e, value3 e, value4 e, value5 e, value6 e, value7 e,
   value8 e, frontierCheck0 e, frontierCheck1 e, digestLast e]

theorem arithmetic_width : (arithmetic e).length = 24 := rfl
#print axioms arithmetic_width
end StarkGen.Bytecode.Payment.Hand
