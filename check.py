"""Run all finite checks for the three parts of the paper."""
from pathlib import Path
from runpy import run_path

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without optimization to enable assertions.')
    for name in ('higher.py','four.py','verify.py','crosscheck.py'):
        print('\n=== '+name+' ===',flush=True)
        run_path(str(Path(__file__).with_name(name)),run_name='__main__')