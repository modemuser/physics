"""Premise tags of the Lean crystal.

  python scripts/premises.py check    every file has one tag, with names from docs/PREMISES.md
  python scripts/premises.py write [--dry-run]   (re)write the tags from the table below; header-owned
                                      folders (OWNED) and unregistered files are never touched
  python scripts/premises.py spine    which files the named laws (src/lean/Laws.lean) rest on

A tag is one line after a file's imports:  /-! **Rests on:** RULE, LATTICE. (Names: `PREMISES.md`.) -/
The Lean files are under src/lean/; a file's key is its path there without .lean (Physics/E8/Basic).
It says which things that are put in or adopted the file's results are read through. It is assigned
by folder, with the exceptions listed here; a file-by-file review of the older folders is still owed.
"""
import re, glob, os, sys, collections
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, 'src', 'lean')

NAMES = {
 'NET': "a net of meeting places with links",
 'LATTICE': "the body-centred lattice (its own numbers and sums). 25 Nov: it is two four-link nets through each other, joined at every place by one event of two (`TopDown/TopDown/Rule/Bottom.corners_are_two_fours`, `FourLinks.tick8_is_rule`); the files that rest on it stand, not redone",
 'COUNTS': "two counts a cell, ticks and bits, with budget one",
 'RULE': "the one rule for the two counts at rest",
 'TABLES': "two tables a cell (adopted 20 Nov)",
 'LINKS': "amounts on links, going one link a tick",
 'SCATTER': "the three requirements of scattering (R1)",
 'MARK': "a mark is not undone",
 'WRITES': "a horizon writes every tick that arrives",
 'RECORD': "matter shows its whole record every tick (adopted for now)",
 'BOOST': "the boost and its rate",
 'STEP': "the body's step (R10); along a line it follows from TURN",
 'TURN': "a body is a turn in the scattering that follows the local clock",
 'TWOANGLES': "the ruler: two turn angles in turn",
 'AXES': "spin: the move goes along each lattice axis by the spin along it",
 'PARITY': "flips that take the sign of a site's parity",
 'FLOW': "the flow round a moving or turning body, put in",
 'STEADY': "in a field that stays the same, the phase per step is kept",
 'RACE': "the memoryless race; rates are intensities",
 'LIGHT': "light is the difference of the two tables (adopted)",
 'MEETINGS': "a reading is a count of meetings between the two tables (adopted)",
 'CHI': "a cell holds one to five of the static four-number objects (its lines); lines times tables; the word χ is now kept for a quaternion (BOT-103)",
 'TICKS': "only whole ticks count; what is written is the sum of the tick's readings (adopted)",
 'WAYS': "the weight is a ratio of ways (adopted)",
 'GRID': "a body's turn follows the clock inside each possibility of the grid (adopted 24 Nov)",
 'HEATMARK': "a gate hands on the bit and keeps the rest; the rest is heat written to the wall, and that is the mark (adopted 26 Nov, WAL-142)",
 'MEET': "for a pair, the two far places only turn what passes and write nothing of the pair; the one reading is at the meeting (adopted 26 Nov, QUA-089)",
 'ONECOUNT': "the turn of a history is one count that gives both the body's rule and the field's (adopted 25 Nov)",
 'FIELDGRID': "the field's amounts have possibilities; the bodies show the sum over them (adopted 25 Nov)",
 'FOURLINKS': "four lines a place, each forward and backward: two fours joined by one event of two; the tick there is events of two (sum and difference) with turns on single wires (adopted 25 Nov)",
 'UNDO': "an event of two adds, takes as much of one as of the other, and done twice gives back what went in (adopted 25 Nov)",
 'BOUNCE': "a body bounces once every n ticks; inside, n alike steps that add and treat forward and back alike (adopted 25 Nov)",
 'SHOWS': "what a horizon shows is what a reader at it finds (a READING, not adopted; the table of names lists whatever a file rests on, readings too)",
 'SIX': "the six inputs of matter, from the tower",
 'SCALE': "the smallest horizon is the heaviest body (adopted)",
 'MATH': "mathematics only: no premise of the model",
 'TOWER': "the tower's storeys; apart from the main crystal",
 'OLD': "old work, kept building; nothing rests on it",
}
FOLDER = {
 'Statics/Rule': 'COUNTS RULE', 'Statics/Bodies': 'RULE LATTICE', 'Statics/Green': 'LATTICE MATH',
 'Statics/Light': 'RULE STEADY', 'Statics/Curvature': 'RULE MATH', 'Floor': 'MARK WRITES', 'Bridge': 'COUNTS MATH', 'Storeys': 'TOWER MATH',
 'Quantum': 'AXES PARITY LATTICE', 'Dynamics/Field': 'SCATTER LINKS LATTICE',
 'Dynamics/Body': 'AXES PARITY LATTICE', 'Dynamics/Coupling': 'SCATTER AXES', 'Body': 'LINKS TURN',
 'Einstein': 'TABLES MEETINGS', 'Charge': 'TABLES LIGHT', 'Chi': 'CHI MEETINGS',
 'Rule': 'SCATTER LINKS', 'Region': 'SCATTER LINKS', 'Horizon': 'WRITES WAYS',
 'Matter': 'SIX CHI', 'Cosmos': 'COUNTS RULE', 'Util': 'MATH', 'Tower': 'TOWER', 'Archive': 'OLD',
}
FILE = {
 'TopDown/TopDown/Statics/Light/LightBending': 'RULE STEP',
 'TopDown/TopDown/Quantum/BornRace': 'RACE', 'TopDown/TopDown/Quantum/RaceExists': 'RACE',
 'TopDown/TopDown/Quantum/RaceManyOutcomes': 'RACE', 'TopDown/TopDown/Quantum/RaceSteering': 'RACE',
 'TopDown/TopDown/Quantum/FeynmanPaths': 'MATH', 'TopDown/TopDown/Quantum/EntanglementYardstick': 'MATH', 'TopDown/TopDown/Quantum/RecordsAndPlace': 'MARK MATH', 'TopDown/TopDown/Quantum/SpecialRelativity': 'AXES SCATTER LATTICE',
 'TopDown/TopDown/Dynamics/Field/LinkWeightsStress': 'SCATTER LINKS', 'TopDown/TopDown/Dynamics/Field/Shares': 'COUNTS',
 'TopDown/TopDown/Dynamics/Body/MassLaw': 'LINKS MATH', 'TopDown/TopDown/Chi/KeptFlow': 'AXES PARITY LATTICE FOURLINKS SCATTER CHI LINKS MATH', 'TopDown/TopDown/Floor/NoGrowthNoReals': 'MATH', 'TopDown/TopDown/Floor/StreamSpread': 'COUNTS MATH', 'TopDown/TopDown/Floor/GateOfThree': 'COUNTS MATH', 'TopDown/TopDown/Floor/RingClocks': 'COUNTS MATH', 'TopDown/TopDown/Floor/ArmLoops': 'COUNTS MATH', 'TopDown/TopDown/Floor/Twist': 'COUNTS MATH', 'TopDown/TopDown/Bridge/RoofIsThePlace': 'TOWER FOURLINKS SCATTER LATTICE COUNTS MATH', 'TopDown/TopDown/Body/PairTurns': 'AXES PARITY LATTICE SCATTER LINKS MATH', 'Physics/E8/TwoFoursInE8': 'TOWER FOURLINKS COUNTS MATH', 'TopDown/TopDown/Rule/NoMeetingOfThree': 'SCATTER FOURLINKS LATTICE MATH', 'TopDown/TopDown/Rule/RoundsAsTurns': 'SCATTER LATTICE MATH', 'TopDown/TopDown/Bridge/BoxInvariants': 'COUNTS MATH', 'TopDown/TopDown/Bridge/SeamAndEdge': 'COUNTS MATH', 'TopDown/TopDown/Quantum/CubicIsRotorSign': 'AXES SCATTER LINKS MATH', 'TopDown/TopDown/Rule/PowerOfTwoReach': 'SCATTER FOURLINKS LATTICE MATH', 'TopDown/TopDown/Bridge/LoopSign': 'COUNTS MATH', 'TopDown/TopDown/Rule/ThirdsQuaternion': 'SCATTER LATTICE MATH CHI', 'TopDown/TopDown/Quantum/ThreeMirrors': 'AXES PARITY LATTICE LINKS COUNTS MATH', 'TopDown/TopDown/Matter/MassPairing': 'SIX CHI', 'TopDown/TopDown/Quantum/FixedOrderHand': 'AXES PARITY LATTICE LINKS MATH', 'TopDown/TopDown/Bridge/TopDownRequirements': 'COUNTS MATH', 'TopDown/TopDown/Einstein/ClockRootUnique': 'COUNTS MATH', 'TopDown/TopDown/Body/WeightInertiaUnique': 'AXES PARITY LATTICE SCATTER LINKS TWOANGLES TURN WRITES COUNTS MATH', 'TopDown/TopDown/Floor/DiamondFrame': 'MATH', 'TopDown/TopDown/Quantum/OrderOfThirds': 'SCATTER FOURLINKS AXES PARITY LATTICE MATH', 'TopDown/TopDown/Bridge/RoundsParity': 'SCATTER LATTICE COUNTS MATH', 'TopDown/TopDown/Cosmos/CosmologicalRedshift': 'COUNTS RULE STEADY', 'TopDown/TopDown/Rule/ThreeWayMeeting': 'SCATTER FOURLINKS LATTICE MATH', 'TopDown/TopDown/Horizon/BitAndClock': 'COUNTS WAYS', 'TopDown/TopDown/Rule/TwoFoursOrder': 'SCATTER FOURLINKS AXES PARITY LATTICE MATH', 'TopDown/TopDown/Cosmos/GrowthByGateOfThree': 'COUNTS MATH', 'TopDown/TopDown/Bridge/NotsInPairs': 'TOWER FOURLINKS SCATTER COUNTS MATH', 'TopDown/TopDown/Matter/AnomalySums': 'SIX CHI', 'TopDown/TopDown/Floor/NorUniversal': 'MARK WRITES', 'TopDown/TopDown/Einstein/GravitationalWaves': 'TABLES MEETINGS', 'TopDown/TopDown/Quantum/LoopPhaseSeen': 'AXES PARITY LATTICE', 'TopDown/TopDown/Statics/Bodies/TwoBodiesInRange': 'RULE LATTICE', 'TopDown/TopDown/Statics/Rule/GeodesicEquation': 'COUNTS RULE', 'TopDown/TopDown/Floor/ObserverShareProduct': 'MARK WRITES', 'TopDown/TopDown/Quantum/NoCloning': 'AXES PARITY LATTICE', 'TopDown/TopDown/Floor/GoldenFixedStable': 'MARK WRITES', 'TopDown/TopDown/Chi/DetChiLadder': 'CHI MEETINGS', 'TopDown/TopDown/Matter/ChargeIsKeptFlow': 'SIX CHI', 'TopDown/TopDown/Quantum/PlanckUnit': 'AXES PARITY LATTICE', 'TopDown/TopDown/Body/TimeDilationFromSpeed': 'LINKS TURN LATTICE AXES PARITY WRITES COUNTS', 'TopDown/TopDown/Einstein/RapiditiesAdd': 'COUNTS LINKS STEADY TURN LATTICE AXES PARITY WRITES MATH', 'TopDown/TopDown/Horizon/MaxwellDemon': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH COUNTS STEP WAYS SHOWS', 'TopDown/TopDown/Floor/RecurrenceAndArrow': 'COUNTS MATH', 'TopDown/TopDown/Bridge/EightWires': 'TOWER FOURLINKS SCATTER COUNTS MATH', 'TopDown/TopDown/Quantum/PalindromeWalk': 'AXES PARITY LATTICE', 'TopDown/TopDown/Horizon/HeatPerBit': 'HEATMARK COUNTS WRITES MARK BOUNCE RULE FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Body/MovingParts': 'LINKS TURN LATTICE AXES PARITY WRITES COUNTS', 'TopDown/TopDown/Quantum/LorentzOnNet': 'AXES SCATTER LATTICE', 'TopDown/TopDown/Floor/NumbersFromCounts': 'COUNTS MATH', 'TopDown/TopDown/Quantum/TwoSlits': 'FOURLINKS UNDO MATH', 'TopDown/TopDown/Quantum/BellWhichAssumption': 'NET LINKS MATH', 'TopDown/TopDown/Horizon/SecondLawWithHorizon': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH COUNTS STEP WAYS SHOWS', 'Physics/Particles/FamiliesCount': 'TOWER MATH', 'TopDown/TopDown/Einstein/LightConeCounts': 'COUNTS MATH', 'TopDown/TopDown/Bridge/SignedCounts': 'COUNTS MATH', 'TopDown/TopDown/Bridge/NoTwoSlitFromShares': 'COUNTS MATH', 'TopDown/TopDown/Bridge/LayerParity': 'COUNTS MATH', 'TopDown/TopDown/Statics/Rule/BendingTruncation': 'COUNTS RULE', 'TopDown/TopDown/Einstein/CoincidenceClock': 'COUNTS MATH', 'TopDown/TopDown/Horizon/BekensteinBound': 'COUNTS RULE STEP WAYS SHOWS', 'TopDown/TopDown/Rule/ComplexEventGauge': 'FOURLINKS UNDO MATH', 'TopDown/TopDown/Statics/Bodies/ManyBodiesUnique': 'COUNTS TURN MATH', 'TopDown/TopDown/Einstein/DivergenceStaysNothing': 'SCATTER LINKS LATTICE MATH', 'TopDown/TopDown/Horizon/WrittenOnNetMove': 'FOURLINKS TURN MATH SCATTER AXES', 'TopDown/TopDown/Einstein/StreamsFromGates': 'COUNTS MATH', 'TopDown/TopDown/Chi/ManyChiRanks': 'CHI MEETINGS', 'TopDown/TopDown/Einstein/ClockCountsLight': 'COUNTS MATH', 'TopDown/TopDown/Einstein/LinkStressSmooth': 'MATH', 'TopDown/TopDown/Einstein/RicciFirstOrderFromDefinition': 'RULE FLOW', 'TopDown/TopDown/Einstein/TwistElectricComponents': 'TABLES MEETINGS', 'TopDown/TopDown/Floor/RotorSixth': 'COUNTS MATH', 'TopDown/TopDown/Matter/PianoSixteen': 'MATH', 'TopDown/TopDown/Rule/ComplexEventForced': 'FOURLINKS UNDO MATH', 'TopDown/TopDown/Statics/Bodies/ManyBodiesOwnRate': 'COUNTS TURN MATH', 'TopDown/TopDown/Statics/Rule/BendingSecondOrder': 'COUNTS RULE', 'TopDown/TopDown/Statics/Rule/DelayBentPath': 'RULE STEADY', 'TopDown/TopDown/Horizon/RegionReplay': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH LINKS', 'TopDown/TopDown/Floor/TwoNorsThird': 'COUNTS MATH', 'TopDown/TopDown/Einstein/StaggeredDrift': 'SCATTER LINKS LATTICE', 'TopDown/TopDown/Floor/SelfFedNor': 'COUNTS MATH', 'TopDown/TopDown/Horizon/ReplayByQuarterTurn': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH LINKS', 'TopDown/TopDown/Floor/MeetingCount': 'COUNTS MATH', 'TopDown/TopDown/Floor/EighthTurn': 'FOURLINKS SCATTER MATH', 'TopDown/TopDown/Floor/NinePoints': 'MATH', 'TopDown/TopDown/Floor/LatchNoNews': 'COUNTS MATH', 'TopDown/TopDown/Floor/RingWithWall': 'COUNTS MATH', 'TopDown/TopDown/Cosmos/PartIsWhole': 'COUNTS MATH', 'TopDown/TopDown/Horizon/TapeAndMirror': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH LINKS', 'Physics/E8/RootsAsPieces': 'TOWER MATH', 'TopDown/TopDown/Cosmos/ScrewThirds': 'SCATTER LATTICE MATH', 'TopDown/TopDown/Floor/GateTurn': 'COUNTS TURN FOURLINKS WAYS STEP BOUNCE TICKS MATH', 'TopDown/TopDown/Horizon/MirrorIsTimeBackward': 'LINKS TURN MATH FOURLINKS', 'TopDown/TopDown/Horizon/MirrorFourLinks': 'LINKS TURN MATH', 'Physics/Particles/SlabGauge': 'AXES PARITY LATTICE LINKS MATH', 'Physics/Particles/HandedSlabCount': 'AXES PARITY LATTICE LINKS MATH', 'Physics/Particles/HandedSlab': 'AXES PARITY LATTICE LINKS MATH', 'TopDown/TopDown/Cosmos/HistoryTower': 'MATH', 'TopDown/TopDown/Horizon/MirrorIsSignFlip': 'COUNTS TURN FOURLINKS WAYS STEP BOUNCE TICKS MATH', 'TopDown/TopDown/Horizon/QuarterCircle': 'COUNTS TURN FOURLINKS WAYS STEP BOUNCE TICKS MATH', 'TopDown/TopDown/Horizon/QuarterTurn': 'COUNTS TURN FOURLINKS WAYS MATH', 'TopDown/TopDown/Cosmos/BubbleBound': 'MATH', 'TopDown/TopDown/Floor/GateSeam': 'COUNTS MATH', 'TopDown/TopDown/Floor/BoxRefocus': 'MATH', 'TopDown/TopDown/Body/SteadyAndAxis': 'LINKS STEADY TURN MATH', 'TopDown/TopDown/Floor/NecklaceCount': 'COUNTS MATH', 'TopDown/TopDown/Floor/ListeningCounts': 'COUNTS MATH', 'TopDown/TopDown/Einstein/SteadyMixedRicci': 'TABLES MEETINGS', 'TopDown/TopDown/Floor/HubAndBox': 'COUNTS MATH', 'TopDown/TopDown/Floor/TreeGrading': 'COUNTS MATH', 'TopDown/TopDown/Horizon/BinomialEntropy': 'COUNTS', 'TopDown/TopDown/Chi/RestPair': 'AXES PARITY LATTICE FOURLINKS LINKS SCATTER CHI MATH', 'TopDown/TopDown/Charge/OneShapeBracket': 'TABLES RULE', 'TopDown/TopDown/Horizon/SameTablesIsometry': 'CHI TICKS BOUNCE MATH', 'TopDown/TopDown/Body/SymmetricMix': 'LINKS TURN', 'TopDown/TopDown/Floor/LoopSigns': 'COUNTS MATH', 'TopDown/TopDown/Floor/RingLinksCounts': 'COUNTS MATH', 'TopDown/TopDown/Floor/ArmLoopsJoin': 'COUNTS MATH', 'TopDown/TopDown/Floor/JohnsonRing': 'COUNTS MATH', 'TopDown/TopDown/Floor/AngleAlgebra': 'MATH', 'TopDown/TopDown/Matter/ComplementCharge': 'SIX CHI', 'TopDown/TopDown/Floor/NorNets': 'COUNTS MATH', 'TopDown/TopDown/Floor/RingLinks': 'COUNTS MATH', 'TopDown/TopDown/Horizon/GateHeat': 'HEATMARK COUNTS WRITES MARK BOUNCE RULE FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Horizon/WallSendsBack': 'AXES PARITY LATTICE LINKS TURN WRITES', 'TopDown/TopDown/Body/RulerInStep': 'LINKS TURN', 'TopDown/TopDown/Horizon/WrittenIsOverlap': 'FOURLINKS TURN MATH SCATTER AXES', 'TopDown/TopDown/Floor/BudgetBias': 'MATH', 'TopDown/TopDown/Floor/CoarseRecords': 'MATH', 'TopDown/TopDown/Floor/HorizonCoin': 'MATH', 'TopDown/TopDown/Floor/NandLoop': 'MATH', 'TopDown/TopDown/Floor/NandValve': 'MATH', 'TopDown/TopDown/Floor/NorValve': 'MATH', 'TopDown/TopDown/Horizon/WallOneWay': 'SCATTER LINKS', 'TopDown/TopDown/Horizon/ClockMirror': 'FOURLINKS UNDO TURN AXES PARITY LATTICE SCATTER LINKS TWOANGLES MATH', 'TopDown/TopDown/Quantum/GatherAndBell': 'COUNTS BOUNCE WRITES MARK RULE FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Quantum/RecordsMeet': 'MEET NET LINKS SCATTER COUNTS BOUNCE WRITES MARK RULE FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Quantum/MarkNeedsMeeting': 'AXES PARITY LATTICE FOURLINKS SCATTER CHI COUNTS BOUNCE WRITES MARK RULE UNDO TURN MATH', 'TopDown/TopDown/Chi/SwapStep': 'AXES PARITY LATTICE FOURLINKS SCATTER CHI LINKS MATH', 'TopDown/TopDown/Chi/PairOfChi': 'AXES PARITY LATTICE FOURLINKS LINKS SCATTER CHI MATH', 'TopDown/TopDown/Chi/StepQIsStepE': 'AXES PARITY LATTICE FOURLINKS SCATTER CHI LINKS MATH', 'TopDown/TopDown/Chi/ChiFromQuaternion': 'AXES PARITY LATTICE FOURLINKS SCATTER CHI MATH', 'TopDown/TopDown/Body/SpeedLimit': 'AXES PARITY LATTICE LINKS TURN', 'TopDown/TopDown/Horizon/OnesAndZeros': 'COUNTS BOUNCE WRITES MARK RULE FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Horizon/WallLens': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH SCATTER LINKS', 'TopDown/TopDown/Horizon/WallTwoSides': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Region/RegionSplit': 'SCATTER LINKS', 'TopDown/TopDown/Region/RegionIsMembrane': 'SCATTER LINKS', 'TopDown/TopDown/Rule/RecordSendsWave': 'SCATTER MARK WRITES BOOST LINKS RECORD', 'TopDown/TopDown/Quantum/RaceAndTape': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Horizon/SameFromOutside': 'CHI TICKS BOUNCE MATH', 'TopDown/TopDown/Horizon/WallTape': 'WRITES MARK RULE FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Body/MassAngleKnot': 'AXES PARITY LATTICE SCATTER LINKS TWOANGLES', 'TopDown/TopDown/Body/KeepsSquaresConverse': 'TICKS BOUNCE MATH', 'TopDown/TopDown/Charge/MaxwellOnNetRule': 'NET LIGHT', 'TopDown/TopDown/Dynamics/Body/OwnValuesBoth': 'LINKS MATH', 'TopDown/TopDown/Einstein/EnergyEquationAtBodies': 'TABLES MEETINGS', 'TopDown/TopDown/Quantum/EhrenfestOnLattice': 'AXES PARITY LATTICE', 'TopDown/TopDown/Quantum/NewtonOnSites': 'AXES PARITY LATTICE', 'TopDown/TopDown/Quantum/TurnLossStep': 'FIELDGRID MATH', 'TopDown/TopDown/Region/RegionLoops': 'SCATTER LINKS', 'TopDown/TopDown/Body/MassOnNetWave': 'LINKS TURN', 'TopDown/TopDown/Dynamics/Body/SteadyStepLaw': 'AXES PARITY LATTICE', 'TopDown/TopDown/Einstein/CellSecondSlopes': 'CHI', 'TopDown/TopDown/Einstein/SmoothLogSlope': 'TABLES MEETINGS', 'TopDown/TopDown/Quantum/InertiaFromMotion': 'AXES PARITY LATTICE LINKS TURN', 'TopDown/TopDown/Quantum/NewtonWeakField': 'AXES PARITY LATTICE', 'TopDown/TopDown/Region/RegionSettles': 'SCATTER LINKS', 'TopDown/TopDown/Rule/LinkDriftExact': 'SCATTER LINKS', 'TopDown/TopDown/Rule/ScatterTurnCommute': 'SCATTER BOOST', 'TopDown/TopDown/Statics/Curvature/SmoothSlopes': 'RULE MATH', 'TopDown/TopDown/Rule/RuleFormsSmall': 'SCATTER BOOST', 'TopDown/TopDown/Einstein/QuadratureFourth': 'FLOW MATH', 'TopDown/TopDown/Einstein/RicciIsClockRule': 'COUNTS TURN MATH', 'TopDown/TopDown/Body/RulerOnNetPhases': 'LINKS TWOANGLES MATH', 'TopDown/TopDown/Dynamics/Body/DwellPhases': 'AXES PARITY LATTICE', 'TopDown/TopDown/Body/HandCount': 'LINKS', 'TopDown/TopDown/Quantum/EhrenfestMeans': 'AXES PARITY LATTICE', 'TopDown/TopDown/Dynamics/Body/OwnValues': 'LINKS MATH', 'TopDown/TopDown/Quantum/HeisenbergAboutMean': 'AXES PARITY LATTICE', 'TopDown/TopDown/Rule/RuleReadBackwards': 'SCATTER LINKS', 'TopDown/TopDown/Body/KeepsSquares': 'TICKS BOUNCE MATH', 'TopDown/TopDown/Region/RegionBalance': 'SCATTER LINKS',
 'TopDown/TopDown/Body/BodyTwoAmounts': 'LINKS STEADY TURN', 'TopDown/TopDown/Body/RulerOnNet': 'LINKS TWOANGLES', 'TopDown/TopDown/Body/Handedness': 'LINKS',
 'TopDown/TopDown/Body/SpinOnLinks': 'LINKS AXES', 'TopDown/TopDown/Body/TurnFromBounce': 'TICKS BOUNCE MATH', 'TopDown/TopDown/Body/BounceRate': 'BOUNCE TURN RULE MATH', 'TopDown/TopDown/Body/WriteAndTick': 'COUNTS TURN RULE MATH', 'TopDown/TopDown/Body/TwoWritings': 'COUNTS TURN MATH', 'TopDown/TopDown/Statics/Bodies/TwoBodiesOwnRate': 'COUNTS TURN MATH',
 'TopDown/TopDown/Einstein/LinearisedEinstein': 'RULE FLOW', 'TopDown/TopDown/Einstein/RulerRepair': 'RULE', 'TopDown/TopDown/Einstein/OneBodyCount': 'RULE',
 'TopDown/TopDown/Einstein/Relabelling': 'MATH', 'TopDown/TopDown/Einstein/RicciTwoShares': 'COUNTS MATH', 'TopDown/TopDown/Einstein/RicciTwoSharesInTime': 'COUNTS MATH',
 'TopDown/TopDown/Einstein/MovingBody': 'RULE FLOW', 'TopDown/TopDown/Einstein/TurningBodyExact': 'RULE FLOW', 'TopDown/TopDown/Einstein/FlowSecondOrder': 'RULE FLOW',
 'TopDown/TopDown/Einstein/FlowWeight': 'FLOW', 'TopDown/TopDown/Einstein/FrameDragging': 'RULE FLOW', 'TopDown/TopDown/Einstein/FarFieldMoments': 'MATH',
 'TopDown/TopDown/Einstein/QuadrupoleRadiation': 'FLOW MATH', 'TopDown/TopDown/Einstein/EnergyWeights': 'RULE FLOW', 'TopDown/TopDown/Einstein/TenCountsAsLinks': 'CHI',
 'TopDown/TopDown/Einstein/NearSource': 'RULE', 'TopDown/TopDown/Einstein/CellReading': 'CHI', 'TopDown/TopDown/Einstein/FresnelDragging': 'LINKS BOOST',
 'TopDown/TopDown/Einstein/GeodesicStep': 'STEP', 'TopDown/TopDown/Einstein/ClockOnLinks': 'COUNTS NET CHI MATH', 'TopDown/TopDown/Einstein/PairsOfLines': 'CHI LATTICE MATH', 'TopDown/TopDown/Einstein/ForcedStress': 'RULE CHI MATH', 'TopDown/TopDown/Einstein/OneRuleForTen': 'CHI LATTICE MATH', 'TopDown/TopDown/Einstein/TenOnWires': 'FOURLINKS SCATTER CHI MATH', 'TopDown/TopDown/Einstein/FieldDoesNotWrite': 'COUNTS MATH', 'TopDown/TopDown/Einstein/TriangleCorners': 'MATH', 'TopDown/TopDown/Einstein/LandauLifshitzVariable': 'TABLES MATH',
 'TopDown/TopDown/Charge/Coulomb': 'TABLES RULE', 'TopDown/TopDown/Charge/MaxwellEquations': 'TABLES SCATTER', 'TopDown/TopDown/Charge/MaxwellOnNet': 'NET LIGHT',
 'TopDown/TopDown/Charge/LorentzForce': 'TABLES STEP', 'TopDown/TopDown/Charge/EinsteinMaxwell': 'TABLES RULE', 'TopDown/TopDown/Charge/ChargedHorizon': 'TABLES RULE',
 'TopDown/TopDown/Charge/LightCount': 'LIGHT WAYS', 'TopDown/TopDown/Charge/LightStreams': 'NET', 'TopDown/TopDown/Charge/LightWaves': 'TABLES',
 'TopDown/TopDown/Chi/CellChi': 'CHI', 'TopDown/TopDown/Chi/ChiAlgebra': 'COUNTS', 'TopDown/TopDown/Chi/LinesFrame': 'CHI TABLES', 'TopDown/TopDown/Chi/ChiOnLinks': 'CHI LINKS SCATTER',
 'TopDown/TopDown/Chi/TickOnLines': 'CHI SCATTER', 'TopDown/TopDown/Chi/Stuffing': 'CHI', 'TopDown/TopDown/Chi/PairHop': 'CHI',
 'TopDown/TopDown/Rule/RestFromScatter': 'SCATTER LINKS RECORD', 'TopDown/TopDown/Rule/TickAsRounds': 'SCATTER LATTICE MATH', 'TopDown/TopDown/Rule/TickAsGraph': 'SCATTER LATTICE MATH', 'TopDown/TopDown/Rule/FourLinks': 'FOURLINKS SCATTER MATH', 'TopDown/TopDown/Rule/Bottom': 'FOURLINKS MATH', 'TopDown/TopDown/Rule/SquaresForced': 'UNDO FOURLINKS MATH', 'TopDown/TopDown/Rule/OneDemand': 'UNDO FOURLINKS MATH', 'TopDown/TopDown/Rule/RuleForms': 'SCATTER MARK WRITES BOOST',
 'TopDown/TopDown/Horizon/Membrane': 'WRITES MARK RULE', 'TopDown/TopDown/Horizon/HorizonShows': 'CHI MATH', 'TopDown/TopDown/Horizon/PlaceShows': 'FOURLINKS UNDO TURN MATH', 'TopDown/TopDown/Horizon/MarkFromReading': 'COUNTS TURN BOUNCE WRITES MATH', 'TopDown/TopDown/Horizon/WrittenOnWires': 'FOURLINKS TURN MATH', 'TopDown/TopDown/Horizon/MirrorBehindHorizon': 'COUNTS TURN FOURLINKS MATH', 'TopDown/TopDown/Horizon/ReadOrGrid': 'CHI LINKS MATH', 'TopDown/TopDown/Quantum/GridAtRest': 'GRID TURN RULE MATH', 'TopDown/TopDown/Quantum/GridInTime': 'GRID TURN LINKS ONECOUNT MATH', 'TopDown/TopDown/Quantum/GridPaths': 'GRID TURN ONECOUNT MATH', 'TopDown/TopDown/Quantum/GridStep': 'GRID ONECOUNT SCATTER LINKS TICKS MATH', 'TopDown/TopDown/Quantum/GridAtRestExact': 'GRID TURN RULE MATH', 'TopDown/TopDown/Quantum/FieldInGrid': 'FIELDGRID MATH', 'TopDown/TopDown/Horizon/MatterFrame': 'RECORD', 'TopDown/TopDown/Horizon/Thermodynamics': 'COUNTS',
 'TopDown/TopDown/Horizon/HeatLaws': 'COUNTS MARK', 'TopDown/TopDown/Horizon/HorizonEntropy': 'RULE', 'TopDown/TopDown/Horizon/HorizonCells': 'RULE WAYS',
 'TopDown/TopDown/Horizon/HorizonFactors': 'RULE', 'TopDown/TopDown/Horizon/HorizonTurn': 'RULE STEADY', 'TopDown/TopDown/Horizon/HorizonWays': 'WAYS SHOWS',
 'TopDown/TopDown/Horizon/HorizonShare': 'WAYS', 'TopDown/TopDown/Horizon/WaysBalance': 'WAYS', 'TopDown/TopDown/Horizon/UnruhWeight': 'STEP MATH',
 'TopDown/TopDown/Horizon/TickTurn': 'TICKS MATH', 'TopDown/TopDown/Horizon/AreaOverFour': 'RULE STEP WAYS SHOWS',
 'Physics/E8/Storeys': 'TOWER',
}
SKIP = ('Physics.lean', 'Laws.lean', 'Reached.lean', 'Mixed.lean', 'TopDown.lean', 'Contrib.lean')
TAG = re.compile(r'^/-! \*\*Rests on:\*\* ([A-Z, ]+)\. \(Names: `PREMISES.md`\.\) -/\n', re.M)

TAG_LOOSE = re.compile(r'\*\*Rests on:\*\* ([A-Z, ]+)\.')  # header-owned files: any layout
def lean_files():
    out = []
    for lib in ('Physics', 'Laws', 'Reached', 'Mixed', 'TopDown', 'Contrib'):
        if os.path.isdir(os.path.join(LEAN, lib)):
            out.extend(sorted(glob.glob(os.path.join(LEAN, lib, '**', '*.lean'), recursive=True)))
    return out
def key(f): return os.path.relpath(f, LEAN)[:-5]
OWNED = ('Physics', 'Laws', 'Reached', 'Mixed', 'Contrib')
def owned(f):
    if key(f).split('/')[0] in OWNED: return True
    return key(f).startswith(('TopDown/Bridge/', 'Mixed/Bridge/'))
def want(f):
    """The tags the table gives for f, or None if neither the file nor its folder is registered."""
    k = key(f)
    if k in FILE: return FILE[k].split()
    if os.path.dirname(k) in FOLDER: return FOLDER[os.path.dirname(k)].split()
    return None
def write(dry=False):
    changed = 0
    for f in lean_files():
        if owned(f): continue
        w = want(f)
        if w is None: print("WARNING: not registered, header left alone:", f); continue
        old = open(f).read()
        t = TAG.sub('', old); lines = t.split('\n'); last = max(i for i, l in enumerate(lines) if l.startswith('import '))
        j = last + 1
        while j < len(lines) and lines[j].strip() == '': j += 1
        tag = '/-! **Rests on:** %s. (Names: `PREMISES.md`.) -/' % ', '.join(w)
        lines = lines[:last + 1] + ['', tag, ''] + lines[j:]
        new = '\n'.join(lines)
        if new == old: continue
        changed += 1
        if dry: print("would change:", f)
        else: open(f, 'w').write(new)
    return changed
def check():
    bad = 0; use = collections.Counter()
    for f in lean_files():
        txt = open(f).read()
        m = TAG_LOOSE.findall(txt) if owned(f) else TAG.findall(txt)
        if len(m) != 1: print("no single tag:", f); bad += 1; continue
        ids = [x.strip() for x in m[0].split(',')]
        for i in ids:
            use[i] += 1
            if i not in NAMES: print("unknown premise", i, "in", f); bad += 1
        if owned(f): continue
        w = want(f)
        if w is None: print("not registered:", f); bad += 1
        elif ids != w: print("tag differs from the table:", f); bad += 1
    reg = open(os.path.join(ROOT, 'docs', 'PREMISES.md')).read()
    for i in NAMES:
        if '`%s`' % i not in reg: print("PREMISES.md does not list", i); bad += 1
    print(len(lean_files()), "files checked;", bad, "problems")
    for i, n in use.most_common(): print("  %-10s %3d files  %s" % (i, n, NAMES[i]))
    return bad
def spine():
    imp = {}
    for f in lean_files():
        imp[key(f).replace('/', '.')] = re.findall(r'^import ((?:Physics|Laws|Reached|Mixed|TopDown|Contrib)\.[\w.]+)', open(f).read(), re.M)
    seen = set(); todo = [m for m in imp if m.startswith(('Laws.', 'Reached.'))]
    while todo:
        m = todo.pop()
        if m in seen: continue
        seen.add(m); todo += imp.get(m, [])
    allm = sorted(imp)
    on = sorted(m for m in allm if m in seen); off = sorted(m for m in allm if m not in seen)
    return on, off
if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    if cmd == 'write':
        dry = '--dry-run' in sys.argv
        n = write(dry); print("%d files %s" % (n, "would change (dry run)" if dry else "written"))
    elif cmd == 'spine':
        on, off = spine(); print(len(on), "files under the named laws;", len(off), "not:")
        by = collections.defaultdict(list)
        for m in off: by[m.split('.')[1]].append(m.split('.')[-1])
        for k in sorted(by): print("  %-9s %2d  %s" % (k, len(by[k]), ' '.join(by[k])))
    else: sys.exit(1 if check() else 0)
