"""Run the layout and naming targets bare (their expected-failure marks lifted) and print what each misses."""
import importlib, sys
import physics.tests.targets as T
T.expected_failure = lambda reason: (lambda fn: fn)
for modname in sys.argv[1:]:
    m = importlib.import_module(modname)
    for k, f in list(vars(m).items()):
        if k.startswith("test_") and callable(f):
            try:
                f(); print("PASS", k)
            except Exception as e:
                print("RED ", k, "--", type(e).__name__, str(e)[:400])
